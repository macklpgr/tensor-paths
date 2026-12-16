import Metric
import Mathlib.Algebra.Order.Field.Basic

/-! A local estimate for two nearly saturated pairs. Each endpoint of the
second pair is close to one of the ends of any diameter, in total distance
linear in the second pair's deficit. -/
noncomputable section
namespace TensorPaths
variable {ι : Type} {r d : ι → ι → ℝ} {t : ℝ}

namespace Frame
variable (f : Frame r t)

def near (i : ι) := min (r f.a i) (r f.b i)

lemma coordinates (i : ι) :
    0 ≤ f.S i ∧ 0 ≤ f.X i ∧ f.X i ≤ 1 ∧
    f.S i + Z (f.X i) ≤ f.near i ∧ f.near i ≤ 1/2 + f.S i ∧
    f.near i ≤ 2*Z (f.X i) + f.S i := by
  have hn : 0 ≤ f.S i := by unfold S; linarith [f.sum i]
  have hx : 0 ≤ f.X i := by unfold X; linarith [f.sum i, f.diam f.b i]
  have hy : f.X i ≤ 1 := by unfold X; linarith [f.sum i, f.diam f.a i]
  refine ⟨hn, hx, hy, ?_⟩
  unfold near Z
  rw [f.ax i, f.bx i]
  have l := min_le_left (f.X i+f.S i) (1-f.X i+f.S i)
  have h := min_le_right (f.X i+f.S i) (1-f.X i+f.S i)
  refine ⟨le_min ?_ ?_, by linarith, ?_⟩
  · nlinarith only [sq_nonneg (f.X i)]
  · nlinarith only [sq_nonneg (1-f.X i)]
  · rcases le_total (f.X i) (1/2) with e | e
    · nlinarith only [l, mul_nonneg hx (sub_nonneg.mpr e)]
    · nlinarith only [h, mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr e)]

lemma small (h : t ≤ 1/10) (i : ι) :
    f.near i ≤ 8*t + 4*(Z (f.X i) - f.S i - (f.S i)^2) := by
  obtain ⟨hs, hx, hy, _, _, bound⟩ := f.coordinates i
  have hn := add_nonneg hs (zn ⟨hx,hy⟩)
  have am : 7*f.S i ≤ 8*t+(8/5)*(f.S i+Z (f.X i)) := by
    have aux : (7*f.S i)^2 ≤ (8*t+(8/5)*(f.S i+Z (f.X i)))^2 := by
      nlinarith only [f.triple i, sq_nonneg (8*t-(8/5)*(f.S i+Z (f.X i))),
        mul_nonneg f.ht hn]
    exact le_of_sq_le_sq aux (by linarith only [hn, f.ht])
  linarith only [bound, am, f.triple i, mul_le_mul_of_nonneg_right h hn]

lemma large (h : 1/10 ≤ t) (i : ι) : f.near i ≤ 8*t := by
  obtain ⟨hs, hx, hy, lo, hi, _⟩ := f.coordinates i
  have hn := (add_nonneg hs (zn ⟨hx,hy⟩)).trans lo
  have sq := (f.triple i).trans (mul_le_mul_of_nonneg_left lo f.ht)
  have am : f.S i ≤ t+f.near i/4 := by
    apply le_of_sq_le_sq _ (by linarith only [hn, f.ht])
    nlinarith only [sq, sq_nonneg (t - f.near i/4)]
  linarith only [am, hi, h]

theorem paired (i j : ι) : f.near i + f.near j ≤ 16*t + 4*(1-r i j) := by
  rcases le_total t (1/10) with h | h
  · have hx := f.through 1 i j
    have hi := f.small h i
    have hj := f.small h j
    simp only [site, Q] at hx
    unfold Z at hi hj
    linarith only [hi, hj, hx, sq_nonneg (f.S i-f.S j), sq_nonneg (1-f.X i-f.X j)]
  · linarith only [f.large h i, f.large h j, f.diam i j]
end Frame

theorem pairedStability (h : Admissible d) (a b : ι)
    (diam : ∀ i j, d i j ≤ d a b) (i j : ι) :
    min (d a i) (d b i) + min (d a j) (d b j) ≤ 16*(1-d i j) := by
  rcases (h.nn a b).eq_or_lt with e|pos
  · linarith only [e, min_le_left (d a i) (d b i), min_le_left (d a j) (d b j),
      diam a i, diam a j, h.unit i j]
  have m := (frameOf h a b rfl diam pos).paired i j
  simp only [Frame.near, frameOf, min_div_div_right pos.le] at m
  field_simp at m
  linarith only [m, diam i j]


def radius (d : ι → ι → ℝ) (a b i : ι) := min (d a i) (d b i)

def side (d : ι → ι → ℝ) (a b i : ι) : Bool :=
  decide (d a i ≤ d b i)

lemma commonSide (h : Admissible d) (a b i j : ι)
    (same : side d a b i = side d a b j) :
    d i j ≤ radius d a b i + radius d a b j := by
  unfold side at same
  unfold radius
  by_cases e : d a i ≤ d b i
  · have e' : d a j ≤ d b j := by simpa [e] using same
    rw [min_eq_left e, min_eq_left e', h.symm a i]
    exact h.tri i a j
  · have e' : ¬ d a j ≤ d b j := by simpa [e] using same
    rw [min_eq_right (le_of_not_ge e), min_eq_right (le_of_not_ge e'), h.symm b i]
    exact h.tri i b j

lemma nearbyPort (h : Admissible d) (a b i p : ι) :
    radius d a b p ≤ radius d a b i + d i p := by
  unfold radius
  rcases le_total (d a i) (d b i) with e|e
  · rw [min_eq_left e]
    exact (min_le_left _ _).trans (h.tri a i p)
  · rw [min_eq_right e]
    exact (min_le_right _ _).trans (h.tri b i p)

variable {P : Type} [Fintype P] [DecidableEq P]

/-- Erasing ports whose centres have the same nearest end. Counts of
retained ports are written as sums of indicators. -/
theorem portBudget (h : Admissible d) (a b : ι)
    (old new port : P → ι) (erase : Finset P)
    (allowed : ∀ p ∈ erase, side d a b (old p) = side d a b (new p)) :
    (∑ p, if p ∈ erase then 0 else radius d a b (port p)) +
      (∑ p, (d (new p) (port p) - d (old p) (port p))) ≤
      (∑ p, if p ∈ erase then (0 : ℝ) else 1) +
      ∑ p, (radius d a b (old p) + radius d a b (new p)) := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p _
  by_cases e : p ∈ erase
  · simp only [if_pos e]
    linarith only [commonSide h a b (old p) (new p) (allowed p e),
      h.tri (new p) (old p) (port p), h.symm (new p) (old p)]
  · simp only [if_neg e]
    have nn : 0 ≤ radius d a b (new p) := le_min (h.nn a _) (h.nn b _)
    linarith only [nn, nearbyPort h a b (old p) (port p), h.unit (new p) (port p)]

end TensorPaths
#print axioms TensorPaths.pairedStability
#print axioms TensorPaths.portBudget
