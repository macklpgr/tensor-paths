import Criterion

/-! Exactness and rigidity on the vertex set of positive degree. -/
noncomputable section
open Finset
namespace TensorPaths
variable {ι : Type}

theorem cutAdmissible (x : ι → ℝ) (hx : ∀ i, Bit (x i)) :
    Admissible (fun i j => Q (x i) (x j)) where
  diag i := by rcases hx i with hi|hi <;> norm_num [hi,Q]
  symm i j := by unfold Q; ring
  nn i j := by
    rcases hx i with hi|hi <;> rcases hx j with hj|hj <;> norm_num [Q, hi, hj]
  tri i j k := by
    rcases hx i with hi|hi <;> rcases hx j with hj|hj <;>
      rcases hx k with hk|hk <;> norm_num [Q, hi, hj, hk]
  pt a b i j := by
    rcases hx a with ha|ha <;> rcases hx b with hb|hb <;>
      rcases hx i with hi|hi <;> rcases hx j with hj|hj <;>
      norm_num [Q, ha, hb, hi, hj]
  mass a b i p q w _ _ _ := by
    rcases hx a with ha|ha <;> rcases hx b with hb|hb <;> rcases hx i with hi|hi <;>
      norm_num [Q, ha, hb, hi] <;>
      linarith only [sq_nonneg (p+q+w), sq_nonneg (p+q-w), sq_nonneg (p-q+w), sq_nonneg (-p+q+w)]

namespace Graph
variable [Fintype ι] (G : Graph ι) {d : ι → ι → ℝ} {M L : ℝ}

lemma size_positive [Nonempty ι] (odd : G.AllOdd) : 0 < G.size := by
  apply div_pos _ (by norm_num)
  apply sum_pos _ univ_nonempty
  intro i _
  have h : 0 < (G.adj i).card := by
    obtain ⟨k,hk⟩ := odd i
    omega
  simpa using (show (0:ℝ) < (G.adj i).card by exact_mod_cast h)

lemma unitDiameter [Nonempty ι] (s : G.DegreeBound L) (odd : G.AllOdd)
    (h : Admissible d) (maxCut : G.Maximum M) (large : M ≥ 40*L*(G.size-M))
    (tight : G.total d = M) : ∃ a b, d a b = 1 := by
  classical
  obtain ⟨⟨a,b⟩, _, mx⟩ := exists_max_image (univ : Finset (ι × ι))
    (fun p => d p.1 p.2) univ_nonempty
  have hm : ∀ i j, d i j ≤ d a b := fun i j => mx (i,j) (mem_univ _)
  have pos := G.size_positive odd
  have high : 40*L*(1-d a b) ≤ d a b := by
    by_contra! l
    have u := mul_le_mul_of_nonneg_left (G.upper hm) (show 0 ≤ 1+40*L by linarith [s.1])
    rw [tight] at u
    linarith only [u, large, mul_lt_mul_of_pos_right l pos]
  obtain ⟨c,hc,le⟩ := G.highDiameter s odd a b h rfl hm high
  refine ⟨a, b, le_antisymm (h.unit a b) ?_⟩
  by_contra! lt
  have mp : 0 < M := by
    by_contra! hM
    linarith only [hM, large, mul_pos (show 0 < L by linarith [s.1])
      (show 0 < G.size-M by linarith)]
  have loss : 0 < (1 - d a b)*(M-16*L*(G.size-M)) :=
    mul_pos (by linarith) (by linarith)
  have bound := mul_le_mul_of_nonneg_left (maxCut.2 c hc)
    (show 0 ≤ d a b - 16*L*(1-d a b) by linarith [h.nn a b])
  linarith only [bound, le, tight, loss]

omit [Fintype ι] in
lemma unitSite (h : Admissible d) (a b : ι) (hab : d a b = 1) (i : ι) :
    d b i = 1 - d a i := by
  let f := frameOf h a b hab (h.unit) zero_lt_one
  have bound := f.triple i
  have hs : f.S i = 0 := by
    norm_num at bound
    nlinarith only [bound, show 0 ≤ f.S i from (f.site 1 i).sn]
  have ho := f.ax i
  have hp := f.bx i
  rw [hs, add_zero] at ho hp
  change d a i / 1 = f.X i at ho
  change d b i / 1 = 1-f.X i at hp
  linarith

/-- A maximizing admissible metric is a maximum cut table. -/
theorem optimizer [Nonempty ι] (s : G.DegreeBound L) (odd : G.AllOdd)
    (h : Admissible d) (maxCut : G.Maximum M) (large : M ≥ 40*L*(G.size-M))
    (tight : G.total d = M) :
    ∃ x : ι → ℝ, (∀ i, Bit (x i)) ∧ G.F x = M ∧ d = fun i j => Q (x i) (x j) := by
  obtain ⟨a,b,hab⟩ := G.unitDiameter s odd h maxCut large tight
  let x := d a
  have bx : Box x := fun i => ⟨h.nn a i, h.unit a i⟩
  have bound : ∀ i j, d i j ≤ Q (x i) (x j) := by
    intro i j
    have p := h.pt a b i j
    rw [hab, unitSite h a b hab i, unitSite h a b hab j] at p
    unfold Q x
    linarith only [p]
  have le : G.total d ≤ G.F x := G.monotone bound
  obtain ⟨c,hc,r⟩ := G.round odd x bx
  have up := maxCut.2 c hc
  have bits : ∀ i, Bit (x i) := by
    intro i
    have l : Z (x i) ≤ Y x := single_le_sum (f := fun j => Z (x j))
      (fun j _ => zn (bx j)) (mem_univ i)
    have zero : x i*(1-x i) = 0 :=
      le_antisymm (show Z (x i) ≤ 0 by linarith only [l, tight, le, r, up]) (zn (bx i))
    rcases mul_eq_zero.mp zero with e|e
    · exact Or.inl e
    · exact Or.inr (by linarith)
  refine ⟨x, bits, le_antisymm (maxCut.2 x bits) (tight ▸ le), ?_⟩
  funext i j
  apply le_antisymm (bound i j)
  have u : x j ≤ x i + d i j := h.tri a i j
  have v : x i ≤ x j + d i j := by
    change d a i ≤ d a j + d i j
    rw [h.symm i j]
    exact h.tri a j i
  rcases bits i with hi|hi <;> rcases bits j with hj|hj <;>
    rw [hi,hj] at u v ⊢ <;> norm_num [Q] at * <;> linarith only [u,v,h.nn i j]

theorem exactness [Nonempty ι] (s : G.DegreeBound L) (odd : G.AllOdd)
    (maxCut : G.Maximum M) (large : M ≥ 40*L*(G.size-M)) :
    (∃ d, Admissible d ∧ G.total d = M) ∧
    (∀ d, Admissible d → G.total d ≤ M) ∧
    (∀ d, Admissible d → G.total d = M →
      ∃ x : ι → ℝ, (∀ i, Bit (x i)) ∧ G.F x = M ∧ d = fun i j => Q (x i) (x j)) := by
  obtain ⟨c, hc, eq⟩ := maxCut.1
  exact ⟨⟨_, cutAdmissible c hc, eq⟩, fun _ h => G.cutBound s odd h maxCut large,
    fun _ h => G.optimizer s odd h maxCut large⟩

end Graph
end TensorPaths
#print axioms TensorPaths.cutAdmissible
#print axioms TensorPaths.Graph.optimizer
#print axioms TensorPaths.Graph.exactness
