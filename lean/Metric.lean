import Clipping

/-! From three-site mass inequalities and Ptolemy to local rounding. -/
noncomputable section
namespace TensorPaths
variable {ι : Type}

/-- The mass test is in homogeneous form. Indices may coincide. -/
structure Admissible (d : ι → ι → ℝ) : Prop where
  diag : ∀ i, d i i = 0
  symm : ∀ i j, d i j = d j i
  nn : ∀ i j, 0 ≤ d i j
  tri : ∀ i j k, d i k ≤ d i j + d j k
  pt : ∀ a b i j, d a b * d i j ≤ d a i*d b j + d a j*d b i
  mass : ∀ a b i (p q w : ℝ), 0 ≤ p → 0 ≤ q → 0 ≤ w →
    4*(p*q*d a b + p*w*d a i + q*w*d b i) ≤ (p+q+w)^2

lemma Admissible.unit {d : ι → ι → ℝ} (h : Admissible d) (i j : ι) : d i j ≤ 1 := by
  linarith only [h.mass i j i 1 1 0 (by norm_num) (by norm_num) le_rfl]

lemma stationarity {x s t : ℝ} (xt : 0 ≤ x) (xu : x ≤ 1)
    (sn : 0 ≤ s) (ht : 0 ≤ t)
    (test : ∀ p q w : ℝ, 0 ≤ p → 0 ≤ q → 0 ≤ w →
      4*(p*q + p*w*(x+s) + q*w*(1-x+s)) ≤ (1+t)*(p+q+w)^2) :
    s^2 ≤ t*(s+Z x) := by
  have hz := zn (v := x) ⟨xt, xu⟩
  rcases (add_nonneg sn hz).eq_or_lt with zero|pos
  · have : s = 0 := by linarith
    rw [this]
    nlinarith only [mul_nonneg ht hz]
  have h := test (Z x+x*s) (Z x+(1-x)*s) s
    (add_nonneg hz (mul_nonneg xt sn)) (add_nonneg hz (mul_nonneg (sub_nonneg.mpr xu) sn)) sn
  apply le_of_mul_le_mul_left _ pos
  unfold Z at h ⊢
  linarith only [h]

structure Frame (r : ι → ι → ℝ) (t : ℝ) where
  a : ι
  b : ι
  ht : 0 ≤ t
  diam : ∀ i j, r i j ≤ 1
  sum : ∀ i, 1 ≤ r a i + r b i
  pt : ∀ i j, r i j ≤ r a i*r b j + r a j*r b i
  test : ∀ i (p q w : ℝ), 0 ≤ p → 0 ≤ q → 0 ≤ w →
    4*(p*q + p*w*r a i + q*w*r b i) ≤ (1+t)*(p+q+w)^2

variable {d r : ι → ι → ℝ} {D t : ℝ}

def frameOf (h : Admissible d) (a b : ι) (hd : d a b = D)
    (hm : ∀ i j, d i j ≤ D) (hp : 0 < D) :
    Frame (fun i j => d i j / D) ((1-D)/D) where
  a := a
  b := b
  ht := div_nonneg (by linarith [h.unit a b]) hp.le
  diam := fun i j => (div_le_one hp).mpr (hm i j)
  sum := by
    intro i
    rw [← add_div, le_div_iff₀ hp]
    linarith [h.tri a i b, h.symm i b]
  pt := by
    intro i j
    have a1 := h.pt a b i j
    rw [hd] at a1
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div]
    exact (div_le_div_iff₀ hp (mul_pos hp hp)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_right a1 hp.le])
  test := by
    intro i p q w pn qn wn
    have a1 := h.mass a b i p q w pn qn wn
    rw [hd] at a1
    field_simp
    linarith only [a1]

namespace Frame
variable (f : Frame r t)
def X (i : ι) := (r f.a i - r f.b i + 1)/2
def S (i : ι) := (r f.a i + r f.b i - 1)/2

lemma ax (i : ι) : r f.a i = f.X i + f.S i := by unfold X S; ring
lemma bx (i : ι) : r f.b i = 1-f.X i + f.S i := by unfold X S; ring

def site (L : ℝ) (i : ι) : Site (L*t) where
  x := f.X i
  s := f.S i
  sn := by unfold S; linarith [f.sum i]
  sx := by unfold X S; linarith [f.diam f.b i]
  sr := by unfold X S; linarith [f.diam f.a i]

lemma triple (i : ι) : (f.S i)^2 ≤ t*(f.S i+Z (f.X i)) := by
    apply stationarity _ _ _ f.ht
    · intro p q w pn qn wn
      rw [← f.ax i, ← f.bx i]
      exact f.test i p q w pn qn wn
    · unfold X
      linarith [f.sum i, f.diam f.b i]
    · unfold X
      linarith [f.sum i, f.diam f.a i]
    · unfold S
      linarith [f.sum i]

variable {L : ℝ}
lemma strong (hL : 1 ≤ L) (i : ι) : (f.site L i).strong (1/L) := by
  have p : 0 < L := by linarith
  unfold Site.strong
  rw [show L*t*(1/L) = t by field_simp]
  exact f.triple i

lemma through (L : ℝ) (i j : ι) :
    r i j ≤ Q (f.site L i).x (f.site L j).x + (f.site L i).s + (f.site L j).s +
      2*(f.site L i).s*(f.site L j).s := by
  have h := f.pt i j
  rw [f.ax i, f.bx i, f.ax j, f.bx j] at h
  simp only [site, Q]
  linarith only [h]

def bits (L : ℝ) (i : ι) := (f.site L i).v

lemma boxed (hL : 1 ≤ L) (hu : L*t ≤ 1/40) : Box (f.bits L) :=
  fun i => (f.site L i).box (mul_nonneg (by linarith) f.ht) hu

lemma localBound (hL : 1 ≤ L) (hu : L*t ≤ 1/40) (i j : ι) :
    r i j ≤ Q (f.bits L i) (f.bits L j) + 16*(L*t)*(1-Q (f.bits L i) (f.bits L j)) +
      (1/L)*(Z (f.bits L i)+Z (f.bits L j))/5 := by
  have lp : 0 < L := by linarith
  exact (f.site L i).estimate (f.site L j) (mul_nonneg lp.le f.ht) hu
    (by positivity) ((div_le_one lp).mpr hL) (f.strong hL i) (f.strong hL j)
    _ (f.diam i j) (f.through L i j)

end Frame
end TensorPaths
#print axioms TensorPaths.Frame.localBound
#print axioms TensorPaths.frameOf
