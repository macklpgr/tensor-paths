import Metric
import Mathlib.Data.Fintype.Prod

/-! An exact cut upper bound with a constructive rounding certificate. -/
noncomputable section
open Finset
namespace TensorPaths
variable {ι : Type} [Fintype ι]

namespace Graph
variable (G : Graph ι)

def size := G.total (fun _ _ => 1)
def DegreeBound (L : ℝ) := 1 ≤ L ∧ ∀ i, ((G.adj i).card : ℝ) ≤ 3*L
variable {L : ℝ}
def AllOdd := ∀ i, Odd (G.adj i).card

def Maximum (M : ℝ) : Prop :=
  (∃ c : ι → ℝ, (∀ i, Bit (c i)) ∧ G.F c = M) ∧
  ∀ c : ι → ℝ, (∀ i, Bit (c i)) → G.F c ≤ M

lemma monotone {f g : ι → ι → ℝ} (h : ∀ i j, f i j ≤ g i j) : G.total f ≤ G.total g := by
  unfold total
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j) (by norm_num)

lemma upper {f : ι → ι → ℝ} {D : ℝ} (h : ∀ i j, f i j ≤ D) : G.total f ≤ D * G.size := by
  calc G.total f
   _ ≤ G.total (fun _ _ => D) := G.monotone h
   _ = D*G.size := by
     unfold size total
     rw [← mul_div_assoc]
     simp only [mul_sum, mul_one]

lemma size_nonneg : 0 ≤ G.size := by
  unfold size total
  apply div_nonneg _ (by norm_num)
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by norm_num

lemma endpointSum (x : ι → ℝ) (hx : Box x) (h : G.DegreeBound L) :
    G.total (fun i j => Z (x i)+Z (x j)) ≤ (3*L) * Y x := by
  have a := G.transpose (fun i _ => Z (x i))
  unfold total Y
  simp only [sum_add_distrib]
  rw [a]
  have b : (∑ i, ∑ _j ∈ G.adj i, Z (x i)) ≤ (3*L) * ∑ i, Z (x i) := by
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.2 i) (zn (hx i))
  linarith only [b]

lemma affine (x : ι → ℝ) (t L : ℝ) :
    G.total (fun i j => Q (x i) (x j) + 16*t*(1-Q (x i) (x j)) +
       (1/L)*(Z (x i)+Z (x j))/5) =
    (1-16*t)*G.F x + 16*t*G.size +
       (1/L)*G.total (fun i j => Z (x i)+Z (x j))/5 := by
  unfold total F size total
  simp only [sum_add_distrib, ← sum_div, ← mul_sum, sum_sub_distrib]
  ring

variable {t D M : ℝ} {d r : ι → ι → ℝ}

lemma aggregate (f : Frame r t) (hu : L*t ≤ 1/40) (s : G.DegreeBound L) :
    G.total r ≤ (1-16*(L*t))*G.potential (f.bits L) + 16*(L*t)*G.size := by
  have le := G.monotone (f.localBound s.1 hu)
  rw [G.affine] at le
  have lp : 0 < L := by linarith [s.1]
  have bound := mul_le_mul_of_nonneg_left (G.endpointSum (f.bits L) (f.boxed s.1 hu) s)
    (show 0 ≤ 1/L by positivity)
  rw [show (1/L)*(3*L*Y (f.bits L)) = 3*Y (f.bits L) by field_simp] at bound
  have hn : 0 ≤ Y (f.bits L) := sum_nonneg (fun i _ => zn (f.boxed s.1 hu i))
  unfold potential
  nlinarith only [le, bound, mul_le_mul_of_nonneg_right hu hn]

lemma normalized (d : ι → ι → ℝ) (D : ℝ) :
    G.total (fun i j => d i j / D) = G.total d / D := by
  unfold total
  simp only [← sum_div]
  ring

lemma highDiameter (s : G.DegreeBound L) (odd : G.AllOdd)
    (a b : ι) (h : Admissible d) (hd : d a b = D) (hm : ∀ i j, d i j ≤ D)
    (high : 40*L*(1-D) ≤ D) :
    ∃ c : ι → ℝ, (∀ i, Bit (c i)) ∧
      G.total d ≤ (D - 16*L*(1-D))*G.F c + 16*L*(1-D)*G.size := by
  have hp : 0 < D := by nlinarith [s.1, h.unit a b, hd]
  let f := frameOf h a b hd hm hp
  have small : L*((1-D)/D) ≤ 1/40 := by
    rw [← mul_div_assoc, div_le_iff₀ hp]
    linarith
  have le := G.aggregate f small s
  obtain ⟨c, hc, lr⟩ := G.round odd _ (f.boxed s.1 small)
  refine ⟨c, hc, ?_⟩
  rw [G.normalized] at le
  have l : G.total d / D ≤ (1-16*(L*((1-D)/D)))*G.F c + 16*(L*((1-D)/D))*G.size :=
    le.trans (add_le_add (mul_le_mul_of_nonneg_left lr
      (show 0 ≤ 1-16*(L*((1-D)/D)) by linarith)) le_rfl)
  field_simp at l
  linarith only [l]

lemma largeMargin (R : ℝ) (s : G.DegreeBound L) (hn : 40*L*(G.size-R) ≤ R) :
    0 ≤ R-16*L*(G.size-R) := by
  have h : 0 ≤ 40*L*G.size := mul_nonneg (by linarith [s.1]) G.size_nonneg
  have r : 0 ≤ R := by
    by_contra! l
    nlinarith [s.1]
  linarith

lemma lowScore (s : G.DegreeBound L) (low : D ≤ 40*L*(1-D))
    (large : 40*L*(G.size-M) ≤ M) : D*G.size ≤ M := by
  apply le_of_mul_le_mul_left _ (show 0 < 1+40*L by linarith [s.1])
  linarith only [large, mul_le_mul_of_nonneg_right low G.size_nonneg]

/-- For a specific rounding output of size R, compare it with the
supplied cut of size R₀. This is numerical and does not compute either cut. -/
theorem keepBetter (s : G.DegreeBound L) {R₀ R score : ℝ}
    (large : 40*L*(G.size-R₀) ≤ R₀) (nn : 0 ≤ D) (unit : D ≤ 1)
    (high : 40*L*(1-D) ≤ D)
    (bound : score ≤ (D - 16*L*(1-D))*R + 16*L*(1-D)*G.size) :
    score ≤ max R₀ R := by
  have lp : 0 ≤ L := by linarith only [s.1]
  have mono : 0 ≤ D - 16*L*(1-D) := by linarith only [nn, high]
  have improve := mul_le_mul_of_nonneg_left (le_max_right R₀ R) mono
  have extend : 40*L*(G.size-max R₀ R) ≤ max R₀ R := by
    have e := le_max_left R₀ R
    linarith only [large, e, mul_le_mul_of_nonneg_left e lp]
  have reserve := mul_nonneg (sub_nonneg.mpr unit) (G.largeMargin _ s extend)
  linarith only [bound, improve, reserve]

/-- Retain the better of a given large cut and the rounded cut. -/
theorem roundTable [Nonempty ι] (s : G.DegreeBound L) (odd : G.AllOdd)
    (h : Admissible d) (c₀ : ι → ℝ) (h₀ : ∀ i, Bit (c₀ i))
    (large : 40*L*(G.size-G.F c₀) ≤ G.F c₀) :
    ∃ c : ι → ℝ, (∀ i, Bit (c i)) ∧ G.total d ≤ G.F c := by
  classical
  obtain ⟨⟨a,b⟩, _, mx⟩ := exists_max_image (univ : Finset (ι × ι))
    (fun p => d p.1 p.2) univ_nonempty
  have hm : ∀ i j, d i j ≤ d a b := fun i j => mx (i,j) (mem_univ _)
  rcases le_total (40*L*(1-d a b)) (d a b) with high|low
  · obtain ⟨c, hc, le⟩ := G.highDiameter s odd a b h rfl hm high
    have keep := G.keepBetter s large (h.nn a b) (h.unit a b) high le
    rcases max_choice (G.F c₀) (G.F c) with eq|eq
    · exact ⟨c₀, h₀, keep.trans_eq eq⟩
    · exact ⟨c, hc, keep.trans_eq eq⟩
  · exact ⟨c₀, h₀, (G.upper hm).trans (G.lowScore s low large)⟩

theorem cutBound [Nonempty ι] (s : G.DegreeBound L) (odd : G.AllOdd)
    (h : Admissible d) (maxCut : G.Maximum M) (large : M ≥ 40*L*(G.size-M)) :
    G.total d ≤ M := by
  obtain ⟨c₀, h₀, eq⟩ := maxCut.1
  obtain ⟨c, hc, hb⟩ := G.roundTable s odd h c₀ h₀ (by rw [eq]; exact large)
  exact hb.trans (maxCut.2 c hc)

end Graph
end TensorPaths
#print axioms TensorPaths.Graph.keepBetter
#print axioms TensorPaths.Graph.roundTable
#print axioms TensorPaths.Graph.cutBound
