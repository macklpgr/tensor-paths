import Stars
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum

/-! The explicit twelve-position order. A base vertex is a matched pair
index and a bit selecting one of its two members. Each base vertex has
six labels, one triple per layer. The successor on base vertices is any
permutation. Costs here include all eleven edges within each block. -/
noncomputable section
open Finset
namespace TensorPaths.Paired
variable {α : Type}

abbrev V (α : Type) := α × Bool
abbrev Hub (α : Type) := V α × Bool

inductive Slot | l | a | p | q | b | r
open Slot
abbrev Label (α : Type) := V α × Slot

def move (f : Equiv.Perm (V α)) : Label α → Label α
  | ((i, false), l) => ((i, false), l)
  | ((i, true), l) => ((i, false), r)
  | ((i, z), a) => ((i, !z), a)
  | ((i, z), p) => (f (i, !z), p)
  | ((i, z), q) => (f (i, !z), q)
  | ((i, z), b) => ((i, !z), b)
  | ((i, false), r) => ((i, true), l)
  | ((i, true), r) => ((i, true), r)

def undo (f : Equiv.Perm (V α)) : Label α → Label α
  | (x, p) => (((f.symm x).1, !(f.symm x).2), p)
  | (x, q) => (((f.symm x).1, !(f.symm x).2), q)
  | x => move f x

def order (f : Equiv.Perm (V α)) : Equiv.Perm (Label α) where
  toFun := move f
  invFun := undo f
  left_inv := by
    rintro ⟨⟨i, z⟩, s⟩
    cases s <;> cases z <;> simp [move, undo]
  right_inv := by
    rintro ⟨⟨i, z⟩, s⟩
    cases s <;> cases z <;> simp [move, undo]

theorem boundaries (f : Equiv.Perm (V α)) (i : α) :
    order f ((i,false),l) = ((i,false),l) ∧
    order f ((i,true),r) = ((i,true),r) := ⟨rfl, rfl⟩

def own : Label α → Hub α
  | (x,l) | (x,a) | (x,p) => (x,false)
  | (x,q) | (x,b) | (x,r) => (x,true)

def center : Hub α → Label α
  | (x,false) => (x,a)
  | (x,true) => (x,b)

def middle (d : Label α → Label α → ℝ) (i j : V α) :=
  d (i,a) (j,p) + d (j,p) (j,q) + d (j,q) (i,b)

def segment (d : Label α → Label α → ℝ) (i : V α) :=
  d (i,l) (i,a) + middle d i i + d (i,b) (i,r)

def row (d : Label α → Label α → ℝ) (k : α) :=
  segment d (k,false) + d ((k,false),r) ((k,true),l) + segment d (k,true)

def outside (d : Label α → Label α → ℝ) (k : α) :=
  let u := (k,false)
  let v := (k,true)
  (d (u,l) (v,a) - d (u,l) (u,a)) +
  (d (v,b) (v,l) - d (v,l) (v,a)) +
  (d (u,r) (u,a) - d (u,b) (u,r)) +
  (d (u,b) (v,r) - d (v,b) (v,r))

variable [Fintype α]

def gain (f : Equiv.Perm (V α)) (d : Label α → Label α → ℝ) :=
  ∑ k, (row (fun x y => d (move f x) (move f y)) k - row d k)

lemma split (g : V α → ℝ) :
    ∑ i, g i = ∑ k, (g (k,false) + g (k,true)) := by
  rw [Fintype.sum_prod_type]
  simp [add_comm]

lemma decompose (f : Equiv.Perm (V α)) {d : Label α → Label α → ℝ}
    (hd : Admissible d) :
    gain f d = (∑ k, outside d k) +
      ∑ i, (middle d i (f i) - middle d (f i) (f i)) := by
  rw [sum_sub_distrib, Equiv.sum_comp f (fun i => middle d i i), split, split]
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [row, segment, middle, move, outside, Bool.not_false, Bool.not_true]
  rw [hd.symm ((k,true),l) ((k,false),r)]
  ring

def square (t : Hub α → Hub α → ℝ) (k : α) :=
  let u := (k,false)
  let v := (k,true)
  t (u,false) (v,false) + t (u,true) (v,true) +
  t (u,false) (u,true) + t (v,false) (v,true)

def parallel (t : Hub α → Hub α → ℝ) (i j : V α) :=
  t (i,false) (j,false) + t (i,true) (j,true)

def base (f : Equiv.Perm (V α)) (d : V α → V α → ℝ) :=
  (∑ k, d (k,false) (k,true)) + ∑ i, d i (f i)

def prism (f : Equiv.Perm (V α)) (t : Hub α → Hub α → ℝ) :=
  base f (fun i j => t (i,false) (j,false)) +
  base f (fun i j => t (i,true) (j,true)) + ∑ i, t (i,false) (i,true)

lemma assemble (f : Equiv.Perm (V α)) (t : Hub α → Hub α → ℝ) :
    prism f t = (∑ k, square t k) + ∑ i, parallel t i (f i) := by
  unfold prism base square parallel
  rw [split (fun i => t (i,false) (i,true))]
  simp only [sum_add_distrib]
  ring

omit [Fintype α] in
lemma outsideBound {d : Label α → Label α → ℝ} (h : Admissible d) (k : α) :
    outside d k ≤ square (fun i j => d (center i) (center j)) k := by
  let u := (k,false)
  let v := (k,true)
  simp only [outside, square, center]
  linarith only [h.tri (u,l) (u,a) (v,a), h.tri (v,b) (v,a) (v,l),
    h.tri (u,r) (u,b) (u,a), h.tri (u,b) (v,b) (v,r),
    h.symm (v,b) (v,a), h.symm (v,a) (v,l), h.symm (u,r) (u,b), h.symm (u,b) (u,a)]

omit [Fintype α] in
lemma middleBound {d : Label α → Label α → ℝ} (h : Admissible d) (i j : V α) :
    middle d i j - middle d j j ≤ parallel (fun x y => d (center x) (center y)) i j := by
  simp only [middle, parallel, center]
  linarith only [h.tri (i,a) (j,a) (j,p), h.tri (j,q) (j,b) (i,b), h.symm (j,b) (i,b)]

theorem project (f : Equiv.Perm (V α)) {d : Label α → Label α → ℝ}
    (hd : Admissible d) :
    gain f d ≤ prism f (fun i j => d (center i) (center j)) := by
  rw [decompose f hd, assemble]
  exact add_le_add (sum_le_sum fun k _ => outsideBound hd k)
    (sum_le_sum fun i _ => middleBound hd i (f i))

theorem lift (f : Equiv.Perm (V α)) {t : Hub α → Hub α → ℝ}
    (ht : Admissible t) : gain f (fun i j => t (own i) (own j)) = prism f t := by
  rw [decompose f (ht.pull own), assemble]
  congr 1
  · apply sum_congr rfl
    intro k _
    simp only [outside, square, own, ht.diag]
    rw [ht.symm ((k,true),true) ((k,true),false), ht.symm ((k,false),true) ((k,false),false)]
    ring
  · apply sum_congr rfl
    intro i _
    simp only [middle, parallel, own, ht.diag]
    rw [ht.symm (f i,true) (i,true)]
    ring

theorem metricEquivalence (f : Equiv.Perm (V α)) (K : ℝ) :
    (∀ d, Admissible d → gain f d ≤ K) ↔
    (∀ t, Admissible t → prism f t ≤ K) := by
  constructor
  · intro h t ht
    rw [← lift f ht]
    exact h _ (ht.pull own)
  · intro h d hd
    exact (project f hd).trans (h _ (hd.pull center))

/-- The owner in the second list, indexed by label in the first. -/
def other (f : Equiv.Perm (V α)) : Label α → Hub α
  | ((k,false),l) => ((k,true),false)
  | ((k,true),l) => ((k,true),true)
  | (i,a) => (i,false)
  | (i,p) => (f.symm i,false)
  | (i,q) => (f.symm i,true)
  | (i,b) => (i,true)
  | ((k,false),r) => ((k,false),false)
  | ((k,true),r) => ((k,false),true)

theorem otherLift (f : Equiv.Perm (V α)) {t : Hub α → Hub α → ℝ}
    (ht : Admissible t) :
    gain f (fun i j => t (other f i) (other f j)) = -prism f t := by
  rw [decompose f (ht.pull (other f)), assemble, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
  congr 1
  · apply sum_congr rfl
    intro k _
    simp only [outside, square, other, ht.diag]
    rw [ht.symm ((k,true),false) ((k,false),false), ht.symm ((k,true),true) ((k,true),false),
        ht.symm ((k,false),true) ((k,false),false), ht.symm ((k,true),true) ((k,false),true)]
    ring
  · apply sum_congr rfl
    intro i _
    simp only [middle, parallel, other, Equiv.symm_apply_apply, ht.diag]
    rw [ht.symm (f i,false) (i,false)]
    ring

def matched (x : α → ℝ) (i : V α) := if i.2 then 1-x i.1 else x i.1
def layers (y : V α → ℝ) (i : Hub α) := if i.2 then 1-y i.1 else y i.1
def word (x : α → ℝ) (s : Label α) := layers (matched x) (own s)

def six (w : Label α → ℝ) (i : V α) : List ℝ :=
  [w (i,l), w (i,a), w (i,p), w (i,q), w (i,b), w (i,r)]

omit [Fintype α] in
theorem pattern (x : α → ℝ) (k : α) :
    let z := x k
    six (word x) (k,false) ++ six (word x) (k,true) =
      [z,z,z,1-z,1-z,1-z,1-z,1-z,1-z,z,z,z] := by
  simp [six, word, layers, matched, own]

omit [Fintype α] in
theorem opposite (f : Equiv.Perm (V α)) (x : α → ℝ) (s : Label α) :
    layers (matched x) (other f (move f s)) = 1 - word x s := by
  rcases s with ⟨⟨k, u⟩, t⟩
  cases t <;> cases u <;> simp [layers, matched, word, move, other, own]

def metric {β : Type} (x : β → ℝ) (i j : β) := Q (x i) (x j)

lemma flipBit {z : ℝ} (hz : Bit z) : Bit (1-z) := by
  rcases hz with h|h <;> simp [h, Bit]

lemma vertical (f : Equiv.Perm (V α)) (y : V α → ℝ) (hy : ∀ i, Bit (y i)) :
    prism f (metric (layers y)) = 2 * base f (metric y) + Fintype.card (V α) := by
  have eq₁ : (fun i j => metric (layers y) (i,true) (j,true)) = metric y := by
    funext i j
    simp only [metric, layers, Q, ↓reduceIte]
    ring
  have eq₂ (i : V α) : metric (layers y) (i,false) (i,true) = 1 := by
    rcases hy i with h|h <;> norm_num [metric, layers, Q, h]
  unfold prism
  rw [eq₁]
  change base f (metric y) + base f (metric y) + _ = _
  simp [eq₂, two_mul]

lemma endPair (z : ℝ) (hz : Bit z) :
    Q z (1-z) - Q z z + (Q (1-z) z - Q (1-z) (1-z)) = 2 := by
  rcases hz with h|h <;> norm_num [h, Q]

lemma compareCuts (f : Equiv.Perm (V α)) {z : Hub α → ℝ} (hz : ∀ i, Bit (z i)) :
    gain f (metric (fun i => z (own i))) = prism f (metric z) ∧
    gain f (metric (fun i => z (other f i))) = -prism f (metric z) := by
  have a₁ : metric (fun i => z (own i)) = (fun i j => metric z (own i) (own j)) := rfl
  have a₂ : metric (fun i => z (other f i)) = (fun i j => metric z (other f i) (other f j)) := rfl
  rw [a₁, a₂]
  have hd : Admissible (metric z) := cutAdmissible z hz
  exact ⟨lift f hd,otherLift f hd⟩

/-- Both signed rows, with the two changed end edges included explicitly.
The first block is indexed by k. The bridge and block boundaries are common. -/
theorem restrictedLift (f : Equiv.Perm (V α)) (x : α → ℝ) (hx : ∀ k, Bit (x k)) (k : α) :
    let y := matched x
    let left := word x ((k,false),l)
    let right := layers y (other f ((k,false),l))
    gain f (metric (word x)) - gain f (metric (fun i => layers y (other f i))) +
      (Q left right - Q left left) + (Q right left - Q right right) =
      4 * base f (metric y) + 2 * Fintype.card (V α) + 2 := by
  have hy (i : V α) : Bit (matched x i) := by
    unfold matched
    split
    · exact flipBit (hx _)
    · exact hx _
  have ht (i : Hub α) : Bit (layers (matched x) i) := by
    unfold layers
    split
    · exact flipBit (hy _)
    · exact hy _
  obtain ⟨a₁, a₂⟩ := compareCuts f ht
  dsimp only
  have hw : word x = (fun i => layers (matched x) (own i)) := rfl
  rw [hw, a₁, a₂, vertical f _ hy]
  have hl : layers (matched x) (own ((k,false),l)) = x k := rfl
  have hr : layers (matched x) (other f ((k,false),l)) = 1-x k := rfl
  dsimp only
  rw [hl, hr, add_assoc, endPair _ (hx k)]
  ring

omit [Fintype α] in
lemma outsideReverse {d : Label α → Label α → ℝ} (h : Admissible d) (k : α) :
    -outside d k ≤ square (fun i j => d (center i) (center j)) k := by
  let u := (k,false)
  let v := (k,true)
  simp only [outside, square, center]
  linarith only [h.tri (u,l) (v,a) (u,a), h.tri (v,l) (v,b) (v,a),
    h.tri (u,b) (u,a) (u,r), h.tri (v,b) (u,b) (v,r),
    h.symm (v,a) (u,a), h.symm (v,l) (v,b), h.symm (v,b) (v,a),
    h.symm (u,b) (u,a), h.symm (u,a) (u,r), h.symm (v,b) (u,b)]

omit [Fintype α] in
lemma middleReverse {d : Label α → Label α → ℝ} (h : Admissible d) (i j : V α) :
    -(middle d i j - middle d j j) ≤ parallel (fun x y => d (center x) (center y)) i j := by
  simp only [middle, parallel, center]
  linarith only [h.tri (j,a) (i,a) (j,p), h.tri (j,q) (i,b) (j,b), h.symm (j,a) (i,a)]

theorem reverse (f : Equiv.Perm (V α)) {d : Label α → Label α → ℝ}
    (hd : Admissible d) :
    -gain f d ≤ prism f (fun i j => d (center i) (center j)) := by
  rw [decompose f hd, assemble, neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
  exact add_le_add (sum_le_sum fun k _ => outsideReverse hd k)
    (sum_le_sum fun i _ => middleReverse hd i (f i))

lemma prismBound (f : Equiv.Perm (V α)) {K : ℝ}
    (upper : ∀ d, Admissible d → base f d ≤ K)
    {t : Hub α → Hub α → ℝ} (ht : Admissible t) :
    prism f t ≤ 2*K + Fintype.card (V α) := by
  unfold prism
  rw [two_mul]
  refine add_le_add (add_le_add (upper _ (ht.pull (fun i => (i,false))))
    (upper _ (ht.pull (fun i => (i,true))))) ?_
  simpa using sum_le_sum (s := (univ : Finset (V α)))
    (fun i _ => ht.unit (i,false) (i,true))

/-- The two sides may have unrelated feasible tables. Only the two new
end increments are left as parameters, each bounded above by one. -/
theorem doubledUpper (f : Equiv.Perm (V α)) {K : ℝ}
    (upper : ∀ d, Admissible d → base f d ≤ K)
    {d₁ d₂ : Label α → Label α → ℝ} (h₁ : Admissible d₁) (h₂ : Admissible d₂)
    (s t : ℝ) (hs : s ≤ 1) (ht : t ≤ 1) :
    gain f d₁ - gain f d₂ + s + t ≤ 4*K + 2*Fintype.card (V α) + 2 := by
  have left := (project f h₁).trans (prismBound f upper (h₁.pull center))
  have right := (reverse f h₂).trans (prismBound f upper (h₂.pull center))
  linarith only [left, right, hs, ht]

end TensorPaths.Paired
#print axioms TensorPaths.Paired.order
#print axioms TensorPaths.Paired.boundaries
#print axioms TensorPaths.Paired.metricEquivalence
#print axioms TensorPaths.Paired.pattern
#print axioms TensorPaths.Paired.opposite
#print axioms TensorPaths.Paired.restrictedLift
#print axioms TensorPaths.Paired.doubledUpper
