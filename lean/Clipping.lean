import Rounding

/-! Scalar estimates for a single common clipping interval. -/
noncomputable section
namespace TensorPaths

structure Site (t : ℝ) where
  x : ℝ
  s : ℝ
  sn : 0 ≤ s
  sx : s ≤ x
  sr : s ≤ 1-x

lemma zn {v : ℝ} (h : 0 ≤ v ∧ v ≤ 1) : 0 ≤ Z v :=
  mul_nonneg h.1 (sub_nonneg.mpr h.2)

namespace Site
variable {t : ℝ}
def c (p : Site t) := min (4*t) (min p.x (1-p.x))
def v (p : Site t) := (p.x-p.c)/(1-2*p.c)

lemma cap (p : Site t) (ht : 0 ≤ t) :
    0 ≤ p.c ∧ p.c ≤ 4*t ∧ p.c ≤ p.x ∧ p.c ≤ 1-p.x := by
  unfold c
  exact ⟨le_min (by positivity) (le_min (p.sn.trans p.sx) (p.sn.trans p.sr)),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

lemma box (p : Site t) (ht : 0 ≤ t) (hu : t ≤ 1/40) :
    0 ≤ p.v ∧ p.v ≤ 1 := by
  obtain ⟨_, h1, h2, h3⟩ := p.cap ht
  have hp : 0 < 1-2*p.c := by linarith
  exact ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith)⟩

lemma recov (p : Site t) (ht : 0 ≤ t) (hu : t ≤ 1/40) :
    p.x = p.c+(1-2*p.c)*p.v := by
  have h : 1-2*p.c ≠ 0 := by linarith [(p.cap ht).2.1]
  unfold v
  linarith only [div_mul_cancel₀ (p.x-p.c) h]

lemma out (p : Site t) (ht : 0 ≤ t) (hu : t ≤ 1/40) (hc : p.c ≠ 4*t) :
    p.s ≤ p.c ∧ Bit p.v := by
  have b : p.c = min p.x (1-p.x) := by
    unfold c at hc ⊢
    exact min_eq_right (le_of_not_ge (fun h => hc (min_eq_left h)))
  refine ⟨b.symm ▸ le_min p.sx p.sr, ?_⟩
  have h := p.recov ht hu
  have pos : 0 < 1-2*p.c := by linarith [(p.cap ht).2.1]
  rcases le_total p.x (1-p.x) with hl|hl
  · left
    have e : p.c = p.x := b.trans (min_eq_left hl)
    exact (mul_eq_zero.mp (show (1-2*p.c)*p.v = 0 by linarith)).resolve_left pos.ne'
  · right
    have e : p.c = 1-p.x := b.trans (min_eq_right hl)
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (1-2*p.c)*(p.v-1) = 0 by linarith)).resolve_left pos.ne'

variable {w : ℝ}
def strong (p : Site t) (w : ℝ) := p.s^2 ≤ t*w*(p.s+Z p.x)

lemma reserve (p : Site t) (ht : 0 ≤ t) (hu : t ≤ 1/40)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hs : p.strong w) (hc : p.c = 4*t) :
    p.s+p.s^2 ≤ Z p.c - 2*(4*t)^2 + w*Z p.v / 5 := by
  have hz := mul_nonneg hw (zn (p.box ht hu))
  have e : Z p.x = 4*t*(1-4*t)+(1-8*t)^2*Z p.v := by
    rw [p.recov ht hu, hc]
    unfold Z
    ring
  unfold strong at hs
  rw [e] at hs
  have a : p.s^2 ≤ t * (p.s + 4*t + (1-8*t)^2*(w*Z p.v)) := by
    apply hs.trans
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ht
    nlinarith only [mul_le_mul_of_nonneg_right hw1 p.sn, mul_le_mul_of_nonneg_right hw1 ht,
      mul_nonneg hw (sq_nonneg t)]
  have lin : 5*p.s ≤ 13*t+(1-8*t)^2*(w*Z p.v) := by
    rcases ht.eq_or_lt with he|he
    · subst t
      norm_num at a ⊢
      nlinarith only [a, hz, p.sn]
    apply le_of_mul_le_mul_left _ he
    nlinarith only [a, sq_nonneg (p.s-3*t)]
  have second : 5*(p.s+p.s^2) ≤ (13+33*t)*t+(1+6*t)*(1-8*t)^2*(w*Z p.v) := by
    nlinarith only [a, mul_le_mul_of_nonneg_left lin (show 0 ≤ 1+t by linarith)]
  have u : (1+6*t)*(1-8*t)^2 ≤ 1 := by
    have k : (1+6*t)*(1-8*t) ≤ 1 := by nlinarith
    nlinarith only [ht, mul_le_mul_of_nonneg_right k (show 0 ≤ 1-8*t by linarith)]
  rw [hc, Z]
  nlinarith only [second, mul_le_mul_of_nonneg_right u hz,
    mul_le_mul_of_nonneg_right (show 273*t ≤ 7 by linarith) ht]

lemma budget (p : Site t) (ht : 0 ≤ t) (hu : t ≤ 1/40)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hs : p.strong w) :
    p.s+p.s^2 ≤ Z p.c + 2*(4*t)^2 + w*Z p.v / 5 := by
  by_cases h : p.c = 4*t
  · nlinarith only [p.reserve ht hu hw hw1 hs h, sq_nonneg (4*t)]
  obtain ⟨hn, hc, _⟩ := p.cap ht
  have hs := (p.out ht hu h).1
  have hz := mul_nonneg hw (zn (p.box ht hu))
  rw [Z]
  nlinarith only [hz, hs, mul_self_le_mul_self p.sn hs, mul_self_le_mul_self hn hc]

lemma estimate (p r : Site t) (ht : 0 ≤ t) (hu : t ≤ 1/40)
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hs : p.strong w) (hr : r.strong w) (d : ℝ)
    (diam : d ≤ 1) (pt : d ≤ Q p.x r.x + p.s + r.s + 2*p.s*r.s) :
    d ≤ Q p.v r.v + 16*t*(1-Q p.v r.v) + w*(Z p.v+Z r.v)/5 := by
  have id : Q p.x r.x = Q p.v r.v + Q p.c r.c * (1 - 2*Q p.v r.v) := by
    rw [p.recov ht hu, r.recov ht hu]
    unfold Q
    ring
  obtain ⟨pc, pu, _⟩ := p.cap ht
  obtain ⟨rc, ru, _⟩ := r.cap ht
  have a : Z p.c + Z r.c ≤ Q p.c r.c := by
    unfold Z Q
    nlinarith only [sq_nonneg (p.c-r.c)]
  have b : Q p.c r.c ≤ 8*t := by
    unfold Q
    nlinarith only [pu, ru, mul_nonneg pc rc]
  have u : 0 ≤ 1-Q p.v r.v := by
    obtain ⟨h, k⟩ := p.box ht hu
    obtain ⟨l, m⟩ := r.box ht hu
    unfold Q
    nlinarith only [mul_nonneg h l, mul_nonneg (sub_nonneg.mpr k) (sub_nonneg.mpr m)]
  by_cases h : p.c = 4*t ∨ r.c = 4*t
  · have comb : p.s+p.s^2 + (r.s+r.s^2) ≤ Z p.c + Z r.c + w*(Z p.v+Z r.v)/5 := by
      rcases h with h|h
      · linarith only [p.reserve ht hu hw hw1 hs h, r.budget ht hu hw hw1 hr]
      · linarith only [p.budget ht hu hw hw1 hs, r.reserve ht hu hw hw1 hr h]
    nlinarith only [pt, id, a, comb, sq_nonneg (p.s-r.s), mul_le_mul_of_nonneg_right b u]
  push_neg at h
  obtain ⟨ps, pb⟩ := p.out ht hu h.1
  obtain ⟨rs, rb⟩ := r.out ht hu h.2
  have bits : Q p.v r.v = 0 ∨ Q p.v r.v = 1 := by
    rcases pb with p0|p1 <;> rcases rb with r0|r1 <;> norm_num [Q, *]
  have pz := mul_nonneg hw (zn (p.box ht hu))
  have rz := mul_nonneg hw (zn (r.box ht hu))
  rcases bits with hv|hv
  · rw [hv] at id ⊢
    unfold Q at id pt
    nlinarith only [pt, id, ps, rs, mul_le_mul ps rs r.sn pc, pu, ru, pz, rz]
  · rw [hv]
    linarith only [diam, pz, rz]

end Site
end TensorPaths
#print axioms TensorPaths.Site.estimate
