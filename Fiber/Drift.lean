module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum

public section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Filter Function

namespace Fiber

/-- Position and velocity in local coordinates, rotated by a half turn in the
lower torus. The third components do not enter the momentum calculation. -/
structure State where
  x : ℝ
  y : ℝ
  r : ℝ
  u : ℝ
  v : ℝ

@[expose] def mom (p : State) := p.x * p.v - p.y * p.u
@[expose] noncomputable def height (p : State) := mom p * (32 - p.x / p.r)

@[expose] def Good (p : State) : Prop :=
  0 ≤ p.y ∧ 0 < p.r ∧ p.r ≤ 14 ∧ p.r^2 = p.x^2 + p.y^2 ∧ mom p ≠ 0

@[expose] def Chord (p q : State) : Prop :=
  ∃ t : ℝ, 0 < t ∧ q.x = p.x + t*p.u ∧ q.y = p.y + t*p.v ∧
    q.u = p.u ∧ q.v = p.v

@[expose] def Side (q s : State) : Prop :=
  s.x = q.x ∧ s.y = q.y ∧ s.r = q.r ∧
    ∃ k : ℝ, s.u = q.u + k*q.x ∧ s.v = q.v + k*q.y

@[expose] def Seam (q s : State) : Prop :=
  q.y = 0 ∧ q.v < 0 ∧ s.y = 0 ∧ s.x = 1-q.x ∧ s.v = -q.v ∧
    (q.x < 0 ∨ 1 < q.x)

@[expose] def Port (q s : State) : Prop :=
  q.y = 0 ∧ q.v < 0 ∧ s.y = 0 ∧ s.x = q.x ∧ s.v = -q.v

theorem travel {p q : State} (h : Chord p q) : mom q = mom p := by
  obtain ⟨_, _, hx, hy, hu, hv⟩ := h
  unfold mom
  rw [hx, hy, hu, hv]
  ring

theorem horizontal_bound {p : State} (h : Good p) :
    -1 ≤ p.x / p.r ∧ p.x / p.r ≤ 1 := by
  obtain ⟨_, hr, _, hsq, _⟩ := h
  constructor
  · rw [le_div_iff₀ hr]
    nlinarith [sq_nonneg p.y]
  · rw [div_le_iff₀ hr]
    nlinarith [sq_nonneg p.y]

theorem chord_height {p q : State} (hp : Good p) (hq : Good q)
    (h : Chord p q) : height p < height q := by
  have he := travel h
  obtain ⟨py, pr, _, ps, pm⟩ := hp
  obtain ⟨qy, qr, _, qs, _⟩ := hq
  obtain ⟨t, ht, hx, hy, _, _⟩ := h
  have hd : p.x*q.y-q.x*p.y = t*mom p := by
    rw [hx, hy]
    unfold mom
    ring
  have hd' : 0 < (p.x*q.y-q.x*p.y)^2 := by
    rw [hd]
    exact sq_pos_of_ne_zero (mul_ne_zero ht.ne' pm)
  have heq : (p.r*q.r)^2 = (p.x*q.x+p.y*q.y)^2 + (p.x*q.y-q.x*p.y)^2 := by
    rw [mul_pow, ps, qs]
    ring
  have hprod := mul_pos pr qr
  have hs : 0 < p.r*q.r+(-p.x*q.x+p.y*q.y) := by
    by_contra! hle
    nlinarith [mul_nonneg (show 0 ≤ (p.x*q.x+p.y*q.y) - p.r*q.r by nlinarith)
      (show 0 ≤ (p.x*q.x+p.y*q.y) + p.r*q.r by nlinarith)]
  have hid : (p.x*q.r-q.x*p.r)*(p.y*q.r+q.y*p.r) =
      (p.x*q.y-q.x*p.y)*(p.r*q.r+(-p.x*q.x+p.y*q.y)) := by
    linear_combination p.x*p.y*qs - q.x*q.y*ps
  have hpos : 0 < mom p*(p.x*q.r-q.x*p.r)*(p.y*q.r+q.y*p.r) := by
    rw [mul_assoc, hid, hd, ← mul_assoc, mul_left_comm (mom p) t, ← sq]
    exact mul_pos (mul_pos ht (sq_pos_of_ne_zero pm)) hs
  have ht' := pos_of_mul_pos_left hpos
    (add_nonneg (mul_nonneg py qr.le) (mul_nonneg qy pr.le))
  unfold height
  rw [he]
  field_simp
  nlinarith only [ht']

theorem side_step {q s : State} (h : Side q s) :
    mom s = mom q ∧ height s = height q := by
  obtain ⟨hx, hy, hr, k, hu, hv⟩ := h
  have hm : mom s = mom q := by
    unfold mom
    rw [hx, hy, hu, hv]
    ring
  exact ⟨hm, by unfold height; rw [hm, hx, hr]⟩

theorem seam_step {q s : State} (hq : Good q) (hs : Good s) (h : Seam q s) :
    (0 < mom s ↔ 0 < mom q) ∧ height q < height s := by
  have bq := horizontal_bound hq
  have bs := horizontal_bound hs
  obtain ⟨qy, qv, sy, sx, sv, hgate⟩ := h
  have hm : mom s = mom q - q.v := by
    unfold mom
    rw [qy, sy, sx, sv]
    ring
  have hxq : -14 ≤ q.x ∧ q.x ≤ 14 := by
    obtain ⟨_, hr, hr', hrq, _⟩ := hq
    constructor <;> nlinarith [sq_nonneg q.y]
  have hxs : -14 ≤ s.x ∧ s.x ≤ 14 := by
    obtain ⟨_, hr, hr', hrs, _⟩ := hs
    constructor <;> nlinarith [sq_nonneg s.y]
  constructor
  · rw [hm]
    constructor
    · intro hi
      rcases hgate with hneg|hpos
      · unfold mom
        rw [qy, zero_mul, sub_zero]
        exact mul_pos_of_neg_of_neg hneg qv
      · unfold mom at hi
        rw [qy, zero_mul, sub_zero] at hi
        nlinarith
    · intro hi
      linarith
  · have aux : ∀ a b : ℝ, -14 ≤ a ∧ a ≤ 14 → -1 ≤ b ∧ b ≤ 1 → a*b ≤ 14 := by
      intro a b ha hb
      rcases le_total a 0 with hn|hn
      · nlinarith
      · nlinarith
    have low : 0 < 32 - q.x*(q.x/q.r) - s.x*(s.x/s.r) := by
      linarith [aux _ _ hxq bq, aux _ _ hxs bs]
    have eq : height s - height q =
        -q.v * (32 - q.x*(q.x/q.r) - s.x*(s.x/s.r)) := by
      unfold height mom
      rw [qy, sy, sv, sx]
      ring
    exact sub_pos.mp (eq.symm ▸ mul_pos (neg_pos.mpr qv) low :
      0 < height s - height q)


theorem from_port {s : State} (hy : s.y = 0) (hv : 0 < s.v) :
    (0 < mom s ↔ 0 < s.x) := by
  unfold mom
  rw [hy, zero_mul, sub_zero, mul_pos_iff_of_pos_right hv]

theorem to_port {p q s : State} (hq : Good q)
    (ht : Chord p q) (h : Port q s) : (0 < s.x ↔ ¬ 0 < mom p) := by
  obtain ⟨qy, qv, _, sx, _⟩ := h
  have hn := hq.2.2.2.2
  rw [← travel ht, sx]
  unfold mom at hn ⊢
  rw [qy, zero_mul, sub_zero] at hn ⊢
  constructor
  · intro hx
    exact not_lt.mpr (mul_neg_of_pos_of_neg hx qv).le
  · contrapose!
    intro hx
    have hne : q.x ≠ 0 := left_ne_zero_of_mul hn
    exact mul_pos_of_neg_of_neg (lt_of_le_of_ne hx hne) qv

theorem regular_step {p q s : State} (hp : Good p) (hq : Good q) (hs : Good s)
    (ht : Chord p q) (h : Side q s ∨ Seam q s) :
    (0 < mom s ↔ 0 < mom p) ∧ height p < height s := by
  have hd := chord_height hp hq ht
  rw [← travel ht]
  rcases h with hw|hg
  · rw [(side_step hw).1, (side_step hw).2]
    exact ⟨Iff.rfl, hd⟩
  · exact ⟨(seam_step hq hs hg).1, hd.trans (seam_step hq hs hg).2⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {T : Ω → Ω}

theorem eventually_breaks (hT : MeasurePreserving T μ μ) (H : Ω → ℝ)
    (hm : Measurable H) :
    ∀ᵐ w ∂μ, ∃ n : ℕ, ¬ H (T^[n] w) < H (T (T^[n] w)) := by
  have recurs : ∀ᵐ w ∂μ, ∀ b : ℚ, H w < b →
      ∃ᶠ n in atTop, H (T^[n] w) < b := by
    refine ae_all_iff.mpr fun b => ?_
    exact hT.conservative.ae_mem_imp_frequently_image_mem
      (s := {w | H w < (b : ℝ)}) (hm (measurableSet_Iio)).nullMeasurableSet
  filter_upwards [recurs] with w hw
  by_contra! h
  have mono : StrictMono (fun n : ℕ => H (T^[n] w)) := by
    refine strictMono_nat_of_lt_succ fun n => ?_
    change H (T^[n] w) < H (T^[n.succ] w)
    rw [iterate_succ_apply']
    exact h n
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (h 0)
  obtain ⟨n, hn, hn'⟩ := frequently_atTop.mp (hw b hb) 1
  exact hn'.not_ge (le_trans hb'.le (mono.monotone hn))

/-- Sections start immediately after an event. At a port the closed system
uses the reflected velocity. In the optical system the ray stops there. -/
@[expose] def Event (P : Ω → State) (E : Ω → Prop) (f : Ω → Ω) (w : Ω) : Prop :=
  Good (P w) ∧ Good (P (f w)) ∧
  (E w → (P w).y = 0 ∧ 0 < (P w).v) ∧
  ∃ q, Good q ∧ Chord (P w) q ∧
    ((E (f w) ∧ Port q (P (f w))) ∨
     (¬ E (f w) ∧ (Side q (P (f w)) ∨ Seam q (P (f w)))))

omit [MeasurableSpace Ω] in
theorem increments {P : Ω → State} {E : Ω → Prop} {w : Ω}
    (h : Event P E T w) (hne : ¬ E (T w)) :
    (0 < mom (P (T w)) ↔ 0 < mom (P w)) ∧ height (P w) < height (P (T w)) := by
  obtain ⟨hp, hs, _, q, hq, ht, hcase⟩ := h
  rcases hcase with hcase | hcase
  · exact (hne hcase.1).elim
  · exact regular_step hp hq hs ht hcase.2

omit [MeasurableSpace Ω] in
theorem exit_sign {P : Ω → State} {E : Ω → Prop} {w : Ω}
    (h : Event P E T w) (he : E (T w)) :
    (0 < (P (T w)).x ↔ ¬ 0 < mom (P w)) := by
  obtain ⟨_, _, _, q, hq, ht, hcase⟩ := h
  rcases hcase with hcase | hcase
  · exact to_port hq ht hcase.2
  · exact (hcase.1 he).elim

/-- A finite stationary ensemble of the specified regular steps almost surely
reaches a port. A ray launched at a port reaches the other port first. -/
theorem transmission (hT : MeasurePreserving T μ μ) (P : Ω → State) (E : Ω → Prop)
    (hm : Measurable (fun w => height (P w))) (he : ∀ᵐ w ∂μ, Event P E T w) :
    ∀ᵐ w ∂μ, ∃ n : ℕ, E (T^[n+1] w) ∧
      (∀ j : ℕ, j < n → ¬ E (T^[j+1] w)) ∧
      (E w → (0 < (P (T^[n+1] w)).x ↔ ¬ 0 < (P w).x)) := by
  classical
  have hall : ∀ᵐ w ∂μ, ∀ n : ℕ, Event P E T (T^[n] w) :=
    ae_all_iff.mpr fun n => (hT.quasiMeasurePreserving.iterate n).ae he
  filter_upwards [hall, eventually_breaks hT _ hm] with w hw hb
  have hex : ∃ n : ℕ, E (T^[n+1] w) := by
    obtain ⟨n, hn⟩ := hb
    refine ⟨n, ?_⟩
    rw [iterate_succ_apply']
    by_contra hno
    exact hn (increments (hw n) hno).2
  let n := Nat.find hex
  have pre : ∀ j : ℕ, j < n → ¬ E (T^[j+1] w) := fun _ h => Nat.find_min hex h
  have last : E (T^[n+1] w) := Nat.find_spec hex
  refine ⟨n, last, pre, ?_⟩
  intro hi
  have hs : ∀ j : ℕ, j ≤ n → (0 < mom (P (T^[j] w)) ↔ 0 < (P w).x) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := (hw 0).2.2.1 hi
      exact from_port h.1 h.2
    | succ j ih =>
      intro hj
      have h := pre j hj
      rw [iterate_succ_apply'] at h ⊢
      exact (increments (hw j) h).1.trans (ih (Nat.le_of_succ_le hj))
  rw [iterate_succ_apply'] at last ⊢
  exact (exit_sign (hw n) last).trans (not_congr (hs n le_rfl))

end Fiber
