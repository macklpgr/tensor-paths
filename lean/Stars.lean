import Equality

/-! Exact cut and three-site metric comparisons given the two assignments of
ports to centres. The construction of the paths and the common-edge
cancellation are separate combinatorial arguments. -/
noncomputable section
open Finset
namespace TensorPaths
variable {α β : Type}

theorem Admissible.pull {d : α → α → ℝ} (h : Admissible d) (f : β → α) :
    Admissible (fun i j => d (f i) (f j)) where
  diag i := h.diag (f i)
  symm i j := h.symm (f i) (f j)
  nn i j := h.nn (f i) (f j)
  tri i j k := h.tri (f i) (f j) (f k)
  pt a b i j := h.pt (f a) (f b) (f i) (f j)
  mass a b i := h.mass (f a) (f b) (f i)

namespace Stars
variable {C P : Type} [Fintype P]

/-- Each port represents one edge between its old and new centre. -/
def score (a b : P → C) (r : C → C → ℝ) := ∑ p, r (a p) (b p)

/-- Signed sum after removing the shared connectors from both paths. -/
def gain (a b : P → C) (d : C ⊕ P → C ⊕ P → ℝ) :=
  ∑ p, (d (.inl (b p)) (.inr p) - d (.inl (a p)) (.inr p))

def owner (a : P → C) : C ⊕ P → C := Sum.elim id a

lemma project (a b : P → C) {d : C ⊕ P → C ⊕ P → ℝ} (h : Admissible d) :
    gain a b d ≤ score a b (fun i j => d (.inl i) (.inl j)) := by
  apply sum_le_sum
  intro p _
  have t := h.tri (.inl (b p)) (.inl (a p)) (.inr p)
  rw [h.symm (.inl (b p)) (.inl (a p))] at t
  linarith only [t]

lemma liftScore (a b : P → C) {r : C → C → ℝ} (h : Admissible r) :
    gain a b (fun i j => r (owner a i) (owner a j)) = score a b r := by
  apply sum_congr rfl
  intro p _
  change r (b p) (a p) - r (a p) (a p) = r (a p) (b p)
  rw [h.diag, sub_zero, h.symm]

/-- All upper thresholds agree, without assuming attainment. -/
theorem metricEquivalence (a b : P → C) (K : ℝ) :
    (∀ d, Admissible d → gain a b d ≤ K) ↔
    (∀ r, Admissible r → score a b r ≤ K) := by
  constructor
  · intro h r hr
    rw [← liftScore a b hr]
    exact h _ (hr.pull (owner a))
  · intro h d hd
    exact (project a b hd).trans (h _ (hd.pull Sum.inl))

theorem cutEquivalence (a b : P → C) (K : ℝ) :
    (∀ x : C ⊕ P → ℝ, (∀ i, Bit (x i)) → gain a b (fun i j => Q (x i) (x j)) ≤ K) ↔
    (∀ y : C → ℝ, (∀ i, Bit (y i)) → score a b (fun i j => Q (y i) (y j)) ≤ K) := by
  constructor
  · intro h y hy
    rw [← liftScore a b (cutAdmissible y hy)]
    exact h (fun i => y (owner a i)) (fun i => hy _)
  · intro h x hx
    exact (project a b (cutAdmissible x hx)).trans
      (h (fun i => x (.inl i)) (fun i => hx _))

theorem reverse (a b : P → C) (K : ℝ) :
    (∀ d, Admissible d → gain a b d ≤ K) ↔
    (∀ d, Admissible d → gain b a d ≤ K) := by
  rw [metricEquivalence, metricEquivalence]
  have flip (r : C → C → ℝ) (hr : Admissible r) : score a b r = score b a r :=
    sum_congr rfl fun _ _ => hr.symm _ _
  exact ⟨fun h r hr => (flip r hr) ▸ h r hr, fun h r hr => (flip r hr).symm ▸ h r hr⟩

end Stars

/-- Exact comparison of twice the proposed error with each transported gap. -/
theorem numericalGap (m : ℝ) (hm : 1 ≤ m) :
    2*(152*m/305) < (1-4*(1/2000))*m ∧
    2*((12*(152*m)+2)/915) < 4*(1-4*(1/2000))*m := by
  constructor <;> linarith

end TensorPaths
#print axioms TensorPaths.Stars.metricEquivalence
#print axioms TensorPaths.Stars.cutEquivalence
#print axioms TensorPaths.Stars.reverse
#print axioms TensorPaths.numericalGap
