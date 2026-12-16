import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Rounding an independent cut on a finite graph of odd degrees. -/
noncomputable section
open Finset
namespace TensorPaths
variable {ι : Type} [Fintype ι]

def Q (x y : ℝ) := x + y - 2*x*y
def Z (x : ℝ) := x*(1-x)
def Box (x : ι → ℝ) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ 1
def Bit (x : ℝ) : Prop := x = 0 ∨ x = 1

structure Graph (ι : Type) where
  adj : ι → Finset ι
  symm : ∀ i j, j ∈ adj i ↔ i ∈ adj j
  loopless : ∀ i, i ∉ adj i

namespace Graph
variable (G : Graph ι)

def total (w : ι → ι → ℝ) := (∑ i, ∑ j ∈ G.adj i, w i j) / 2
def F (x : ι → ℝ) := G.total (fun i j => Q (x i) (x j))
def Y (x : ι → ℝ) := ∑ i, Z (x i)
def potential (x : ι → ℝ) := G.F x + Y x

lemma transpose (f : ι → ι → ℝ) :
    ∑ i, ∑ j ∈ G.adj i, f j i = ∑ i, ∑ j ∈ G.adj i, f i j := by
  classical
  have rewriteSum (g : ι → ι → ℝ) :
      ∑ i, ∑ j ∈ G.adj i, g i j = ∑ i, ∑ j, if j ∈ G.adj i then g i j else 0 := by
    apply sum_congr rfl
    intro i _
    rw [← sum_filter]
    congr
    ext j
    simp
  rw [rewriteSum (fun i j => f j i), rewriteSum f, sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [G.symm j i]

def slope (x : ι → ℝ) (i : ι) := (∑ j ∈ G.adj i, (1-2*x j)) + (1-2*x i)

lemma change (x u : ι → ℝ) :
    G.potential (x+u) = G.potential x +
      ∑ i, u i * (G.slope x i - (∑ j ∈ G.adj i, u j) - u i) := by
  have h := G.transpose (fun i j => u i * (1-2*x j))
  have id : ∀ i j, Q ((x+u) i) ((x+u) j) = Q (x i) (x j) +
      u i*(1-2*x j) + u j*(1-2*x i) - 2*u i*u j := by
    intros
    simp only [Q, Pi.add_apply]
    ring
  have z : ∀ i, Z ((x+u) i) = Z (x i) + u i*(1-2*x i) - u i*u i := by
    intro i
    simp only [Z, Pi.add_apply]
    ring
  unfold potential F total Y slope
  simp only [id, z, mul_sub, mul_add, mul_sum, sum_sub_distrib, sum_add_distrib]
  simp only [mul_sub, sum_sub_distrib] at h
  simp only [mul_assoc, ← sum_mul, ← mul_sum] at *
  linarith

open scoped Classical in
def bump (i : ι) (s : ℝ) (j : ι) := if i = j then s else 0

lemma bump_sum (i : ι) (s : ℝ) (f : ι → ℝ) :
    ∑ k, bump i s k * f k = s * f i := by
  classical
  simp [bump, ite_mul]

lemma across (x : ι → ℝ) (i j : ι) (ij : j ∈ G.adj i) (s : ℝ) :
    G.potential (x + (bump i s - bump j s)) =
      G.potential x + s * (G.slope x i - G.slope x j) := by
  classical
  have ji := (G.symm i j).mp ij
  have ne : i ≠ j := by rintro rfl; exact G.loopless i ij
  rw [G.change]
  simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, bump_sum]
  simp [bump, G.loopless, ne, ne.symm, ij, ji, sum_ite_eq]
  ring

lemma alone (x : ι → ℝ) (i : ι) (s : ℝ) :
    G.potential (x + bump i s) =
      G.potential x + s * ((∑ j ∈ G.adj i, (1-2*x j)) + (1-2*x i) - s) := by
  classical
  rw [G.change, bump_sum]
  simp [bump, G.loopless, slope, sum_ite_eq]

open scoped Classical in
def frac (x : ι → ℝ) := univ.filter fun i => ¬ Bit (x i)

lemma fewer {x y : ι → ℝ} (old : ∀ k, Bit (x k) → Bit (y k))
    (i : ι) (new : ¬Bit (x i)) (done : Bit (y i)) :
    (frac y).card < (frac x).card := by
  classical
  apply card_lt_card
  constructor
  · intro k hk
    simp only [frac, mem_filter, mem_univ, true_and] at *
    exact mt (old k) hk
  · intro h
    have := h (show i ∈ frac x by simp [frac, new])
    simp [frac, done] at this

lemma edgeStep (x : ι → ℝ) (hx : Box x) (i j : ι) (ij : j ∈ G.adj i)
    (hi : ¬Bit (x i)) (hj : ¬Bit (x j)) (up : G.slope x j ≤ G.slope x i) :
    ∃ y, Box y ∧ G.potential x ≤ G.potential y ∧ (frac y).card < (frac x).card := by
  classical
  have ne : i ≠ j := by rintro rfl; exact G.loopless i ij
  let s := min (1-x i) (x j)
  let y := x + (bump i s - bump j s)
  have yi : y i = x i + s := by simp [y, bump, ne.symm]
  have yj : y j = x j - s := by simp [y, bump, ne, sub_eq_add_neg]
  have same (k : ι) (ki : i ≠ k) (kj : j ≠ k) : y k = x k := by simp [y, bump, ki, kj]
  have sn : 0 ≤ s := le_min (sub_nonneg.mpr (hx i).2) (hx j).1
  have old : ∀ k, Bit (x k) → Bit (y k) := by
    intro k hk
    rw [same k (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
    exact hk
  refine ⟨y, ?_, ?_, ?_⟩
  · intro k
    by_cases a : i = k
    · rw [← a, yi]
      have h : s ≤ 1-x i := min_le_left _ _
      constructor <;> linarith [(hx i).1]
    by_cases b : j = k
    · rw [← b, yj]
      have h : s ≤ x j := min_le_right _ _
      constructor <;> linarith [(hx j).2]
    rw [same k a b]
    exact hx k
  · unfold y
    rw [G.across x i j ij]
    exact le_add_of_nonneg_right (mul_nonneg sn (sub_nonneg.mpr up))
  · rcases le_total (1-x i) (x j) with h|h
    · apply fewer old i hi
      right
      rw [yi, show s = 1-x i from min_eq_left h]
      ring
    · apply fewer old j hj
      left
      rw [yj, show s = x j from min_eq_right h, sub_self]

omit [Fintype ι] in
lemma integralSlope (x : ι → ℝ) (i : ι) (ho : Odd (G.adj i).card)
    (h : ∀ j ∈ G.adj i, Bit (x j)) :
    (∑ j ∈ G.adj i, (1-2*x j)) ≤ -1 ∨ 1 ≤ (∑ j ∈ G.adj i, (1-2*x j)) := by
  classical
  let s := (G.adj i).filter (fun j => x j = 1)
  have hx : ∑ j ∈ G.adj i, x j = (s.card : ℝ) := by
    calc ∑ j ∈ G.adj i, x j
        _ = ∑ j ∈ G.adj i, if x j = 1 then (1 : ℝ) else 0 := by
          apply sum_congr rfl
          intro j hj
          rcases h j hj with hj'|hj' <;> simp [hj']
        _ = (s.card : ℝ) := by simp [s]
  rw [sum_sub_distrib, ← mul_sum, hx]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  obtain ⟨t, ht⟩ := ho
  rcases lt_or_ge t s.card with hlt|hle
  · left
    have hn : (G.adj i).card + 1 ≤ 2*s.card := by omega
    have hr : ((G.adj i).card : ℝ) + 1 ≤ 2*(s.card : ℝ) := by exact_mod_cast hn
    linarith
  · right
    have hn : 2*s.card+1 ≤ (G.adj i).card := by omega
    have hr : 2*(s.card : ℝ)+1 ≤ ((G.adj i).card : ℝ) := by exact_mod_cast hn
    linarith

lemma singleStep (x : ι → ℝ) (hx : Box x) (i : ι) (hi : ¬Bit (x i))
    (ho : Odd (G.adj i).card) (hn : ∀ j ∈ G.adj i, Bit (x j)) :
    ∃ y, Box y ∧ G.potential x ≤ G.potential y ∧ (frac y).card < (frac x).card := by
  classical
  have h (t : ℝ) (ht : Bit (x i+t))
      (hp : 0 ≤ t * ((∑ j ∈ G.adj i, (1-2*x j)) + (1-2*x i) - t)) :
      ∃ y, Box y ∧ G.potential x ≤ G.potential y ∧ (frac y).card < (frac x).card := by
    refine ⟨x + bump i t, ?_, ?_, ?_⟩
    · intro k
      by_cases ik : i = k
      · rw [← ik]
        simp only [Pi.add_apply, bump, if_true]
        rcases ht with ht|ht <;> rw [ht] <;> norm_num
      simp only [Pi.add_apply, bump, if_neg ik, add_zero]
      exact hx k
    · rw [G.alone]
      exact le_add_of_nonneg_right hp
    · apply fewer _ i hi
      · simpa [bump] using ht
      · intro k hk
        have ik : i ≠ k := by rintro rfl; contradiction
        simpa [bump, ik] using hk
  rcases G.integralSlope x i ho hn with hs|hs
  · apply h (-x i) (Or.inl (by ring))
    apply mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (hx i).1)
    linarith [(hx i).1]
  · apply h (1-x i) (Or.inr (by ring))
    apply mul_nonneg (sub_nonneg.mpr (hx i).2)
    linarith [(hx i).2]

/-- The variance margin, for all finite simple graphs of odd degree. -/
theorem round (odd : ∀ i, Odd (G.adj i).card) (x : ι → ℝ) (hx : Box x) :
    ∃ c : ι → ℝ, (∀ i, Bit (c i)) ∧ G.F x + Y x ≤ G.F c := by
  classical
  generalize h : (frac x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases done : ∀ i, Bit (x i)
    · have zero : Y x = 0 := by
        apply sum_eq_zero
        intro i _
        rcases done i with hi|hi <;> simp [hi, Z]
      exact ⟨x, done, by rw [zero, add_zero]⟩
    obtain ⟨i, hi⟩ := not_forall.mp done
    have step : ∃ y, Box y ∧ G.potential x ≤ G.potential y ∧
        (frac y).card < (frac x).card := by
      by_cases hn : ∀ j ∈ G.adj i, Bit (x j)
      · exact G.singleStep x hx i hi (odd i) hn
      push_neg at hn
      obtain ⟨j, ij, hj⟩ := hn
      rcases le_total (G.slope x j) (G.slope x i) with hu|hu
      · exact G.edgeStep x hx i j ij hi hj hu
      · exact G.edgeStep x hx j i ((G.symm i j).mp ij) hj hi hu
    obtain ⟨y, hy, hxy, lt⟩ := step
    obtain ⟨c, hc, he⟩ := ih _ (lt.trans_eq h) y hy rfl
    exact ⟨c, hc, hxy.trans he⟩

end Graph
end TensorPaths
#print axioms TensorPaths.Graph.round
