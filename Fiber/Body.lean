module

public import Fiber.Sphere
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def axis (i : Bool) : ℝ := if i then 0 else 1
def major (i : Bool) : ℝ := if i then 10 else 9
def minor (i : Bool) : ℝ := if i then 4 else 1
def sgn (i : Bool) : ℝ := if i then 1 else -1

theorem major_pos (i : Bool) : 0 < major i := by cases i <;> norm_num [major]
theorem minor_pos (i : Bool) : 0 < minor i := by cases i <;> norm_num [minor]
theorem sgn_sq (i : Bool) : sgn i ^ 2 = 1 := by cases i <;> norm_num [sgn]

def rad (i : Bool) (p : E) := √((X p - axis i)^2 + Y p^2)
def level (i : Bool) (p : E) := (rad i p - major i)^2 + Z p^2 - minor i^2
def poly (i : Bool) (p : E) :=
  ((X p - axis i)^2 + Y p^2 + Z p^2 + major i^2 - minor i^2)^2 -
    4 * major i^2 * ((X p - axis i)^2 + Y p^2)
def normal (i : Bool) (p : E) : E :=
  pt ((rad i p - major i)*(X p - axis i)/rad i p)
     ((rad i p - major i)*Y p/rad i p) (Z p)
def areaVec (i : Bool) (p : E) : E := rad i p • normal i p

def cell (i : Bool) := {p : E | 0 < sgn i * Y p ∧ level i p < 0}
def solid (i : Bool) := {p : E | 0 ≤ sgn i * Y p ∧ level i p ≤ 0}
def wall (i : Bool) := {p : E | 0 < sgn i * Y p ∧ level i p = 0}
def sheet (i : Bool) := {p : E | 0 ≤ sgn i * Y p ∧ level i p = 0}

def V : Set E := solid true ∪ solid false
def U : Set E := cell true ∪ cell false
def plane : Set E := {p | Y p = 0 ∧ level true p ≤ 0}
def ends : Set E := {p | Y p = 0 ∧ level true p ≤ 0 ∧ 0 ≤ level false p}

def gate : Set E := {p | Y p = 0 ∧ level false p < 0}

def disk (a d : ℝ) : Set D := {u | (u.1-a)^2+u.2^2 ≤ d^2}
def plate (u : D) : E := pt u.1 0 u.2
def port (i : Bool) : Set D :=
  {u | (u.1 - (if i then 10 else -10))^2 + u.2^2 ≤ 16 ∧
       1 ≤ (u.1 - (if i then 10 else -8))^2 + u.2^2}

theorem rad_sq (i : Bool) (p : E) : rad i p ^ 2 = (X p - axis i)^2 + Y p^2 :=
  Real.sq_sqrt (by positivity)

theorem rad_nonneg (i : Bool) (p : E) : 0 ≤ rad i p := Real.sqrt_nonneg _

@[fun_prop] theorem rad_cont (i : Bool) : Continuous (rad i) := by
  unfold rad X Y
  fun_prop

@[fun_prop] theorem level_cont (i : Bool) : Continuous (level i) := by
  unfold level Z
  fun_prop

theorem normal_m (i : Bool) : Measurable (normal i) := by
  have hr := (rad_cont i).measurable
  unfold normal pt X Y Z
  fun_prop

theorem area_m (i : Bool) : Measurable (areaVec i) :=
  (rad_cont i).measurable.smul (normal_m i)

theorem rad_bounds {i : Bool} {p : E} (h : level i p ≤ 0) :
    6 ≤ rad i p ∧ rad i p ≤ 14 ∧ Z p^2 ≤ 16 := by
  unfold level at h
  cases i <;> norm_num [major,minor] at h <;> refine ⟨?_,?_,?_⟩ <;>
    nlinarith [sq_nonneg (Z p)]

theorem rad_pos {i : Bool} {p : E} (h : level i p ≤ 0) : 0 < rad i p :=
  lt_of_lt_of_le (by norm_num) (rad_bounds h).1

theorem nesting {p : E} (h : level false p ≤ 0) : level true p < 0 := by
  have h0 := rad_sq true p
  have h1 := rad_sq false p
  have hr := rad_nonneg true p
  norm_num [level,axis,major,minor] at h0 h1 h ⊢
  have hz : Z p ^ 2 ≤ 1 := by nlinarith [sq_nonneg (rad false p - 9)]
  have hw : rad false p ≤ 10 := by nlinarith [sq_nonneg (Z p)]
  have hl : 8 ≤ rad false p := by nlinarith [sq_nonneg (Z p)]
  have hh : rad true p ≤ 11 := by
    have hx : X p ≤ 11 := by nlinarith [sq_nonneg (Y p)]
    nlinarith
  have he : 7 ≤ rad true p := by
    by_contra! hbad
    have hx : -7 < X p := by nlinarith [sq_nonneg (Y p)]
    nlinarith
  nlinarith

theorem level_norm {i : Bool} {p : E} (h : level i p ≤ 0) : ‖p‖ ≤ 15 := by
  have hb := rad_bounds h
  have he := rad_sq i p
  have ha : 0 ≤ axis i ∧ axis i ≤ 1 := by cases i <;> norm_num [axis]
  have hx : (X p - axis i)^2 ≤ 196 := by nlinarith [sq_nonneg (Y p)]
  have hy : Y p ^ 2 ≤ 196 := by nlinarith [sq_nonneg (X p - axis i)]
  rw [Prod.norm_def,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  change max (max |X p| |Y p|) |Z p| ≤ 15
  simp only [max_le_iff,abs_le]
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,?_⟩⟩ <;> nlinarith

theorem op_cell (i : Bool) : IsOpen (cell i) :=
  (isOpen_lt continuous_const (continuous_const.mul continuous_fst.snd)).inter
    (isOpen_lt (level_cont i) continuous_const)

theorem cl_solid (i : Bool) : IsClosed (solid i) :=
  (isClosed_le continuous_const (continuous_const.mul continuous_fst.snd)).inter
    (isClosed_le (level_cont i) continuous_const)

theorem op_U : IsOpen U := (op_cell true).union (op_cell false)
theorem cl_V : IsClosed V := (cl_solid true).union (cl_solid false)
theorem small_V : Bornology.IsBounded V :=
  isBounded_iff_forall_norm_le.mpr ⟨15,fun _ h => h.elim
    (fun h => level_norm h.2) (fun h => level_norm h.2)⟩

theorem compact_V : IsCompact V := Metric.isCompact_iff_isClosed_bounded.mpr ⟨cl_V,small_V⟩

theorem mem_U {i : Bool} {p : E} (h : p ∈ cell i) : p ∈ U := by
  cases i
  · exact Or.inr h
  · exact Or.inl h

theorem mem_V {i : Bool} {p : E} (h : p ∈ solid i) : p ∈ V := by
  cases i
  · exact Or.inr h
  · exact Or.inl h

theorem U_sub_V : U ⊆ V := by
  intro p h
  exact h.elim (fun h => Or.inl ⟨h.1.le,h.2.le⟩) (fun h => Or.inr ⟨h.1.le,h.2.le⟩)

def billiard : Room := ⟨U,op_U,small_V.subset U_sub_V⟩

theorem on_side {i : Bool} {p : E} (h : 0 < sgn i * Y p) :
    (p ∈ U ↔ level i p < 0) ∧ (p ∈ V ↔ level i p ≤ 0) := by
  cases i <;> simp [U,V,cell,solid,sgn] at h ⊢ <;> simp [h,not_lt.mpr h.le,not_le.mpr h,h.le]

theorem on_plane {p : E} (h : Y p = 0) :
    p ∉ U ∧ (p ∈ V ↔ level true p ≤ 0) := by
  simp only [U,V,cell,solid,mem_union,mem_ofPred,h,mul_zero,le_refl,lt_self_iff_false,
    false_and,true_and,false_or,not_false_eq_true]
  exact or_iff_left_of_imp (fun h => (nesting h).le)

theorem poly_smooth (i : Bool) : ContDiff ℝ ⊤ (poly i) := by
  unfold poly X Y Z
  fun_prop

theorem poly_sign (i : Bool) (p : E) :
    (poly i p < 0 ↔ level i p < 0) ∧ (poly i p = 0 ↔ level i p = 0) ∧
    (0 < poly i p ↔ 0 < level i p) := by
  have h : 0 < (rad i p + major i)^2 + Z p^2 - minor i^2 := by
    have hr := rad_nonneg i p
    cases i <;> norm_num [major,minor] <;> nlinarith [sq_nonneg (Z p)]
  have he : poly i p = level i p * ((rad i p + major i)^2 + Z p^2 - minor i^2) := by
    unfold poly level
    rw [← rad_sq]
    ring
  rw [he,mul_eq_zero,or_iff_left h.ne',mul_pos_iff_of_pos_right h]
  refine ⟨⟨fun h0 => ?_,fun h0 => mul_neg_of_neg_of_pos h0 h⟩,Iff.rfl,Iff.rfl⟩
  exact lt_of_not_ge fun hn => h0.not_ge (mul_nonneg hn h.le)

theorem normal_sq {i : Bool} {p : E} (h : level i p = 0) :
    dp (normal i p) (normal i p) = minor i ^ 2 := by
  have hr := rad_pos h.le
  set r := rad i p
  have he : r^2 = (X p - axis i)^2 + Y p^2 := rad_sq i p
  change (r-major i)^2 + Z p^2 - minor i^2 = 0 at h
  change ((r-major i)*(X p-axis i)/r)*((r-major i)*(X p-axis i)/r) +
    ((r-major i)*Y p/r)*((r-major i)*Y p/r) + Z p*Z p = _
  field_simp
  linear_combination r^2 * h - (r-major i)^2 * he

theorem normal_good {i : Bool} {p : E} (h : level i p = 0) :
    0 < dp (normal i p) (normal i p) := by
  rw [normal_sq h]
  exact sq_pos_of_pos (minor_pos _)

theorem poly_deriv {i : Bool} {p : E} (h : level i p = 0) (v : E) :
    HasDerivAt (fun t => poly i (line p v t))
      (8*major i*rad i p*dp (normal i p) v) 0 := by
  have d (a k : ℝ) : HasDerivAt (fun t : ℝ => (a+t*k)^2)
      (2*a*k) 0 := by
    convert (((hasDerivAt_id' (0 : ℝ)).mul_const k).const_add a).pow 2 using 1
    simp
  have de : HasDerivAt (fun t : ℝ => (X p + t*X v-axis i)^2)
      (2*(X p-axis i)*X v) 0 := by
    simpa only [sub_add_eq_add_sub] using d (X p-axis i) (X v)
  have dxy := de.add (d (Y p) (Y v))
  have dall := ((((dxy.add (d (Z p) (Z v))).add_const (major i ^ 2)).sub_const
    (minor i^2)).pow 2).sub (dxy.const_mul (4*major i^2))
  have hr := rad_pos h.le
  have hs := rad_sq i p
  have hlevel : (X p-axis i)^2+Y p^2+Z p^2+major i^2-minor i^2 =
      2*major i*rad i p := by unfold level at h; linarith
  simp only [Pi.add_apply, zero_mul, add_zero, Nat.cast_ofNat, Nat.reduceSub, pow_one, hlevel] at dall
  convert dall using 1
  · rfl
  change 8*major i*rad i p*(((rad i p-major i)*(X p-axis i)/rad i p)*X v +
    ((rad i p-major i)*Y p/rad i p)*Y v + Z p*Z v) = _
  field_simp
  ring

theorem right_pos {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a 0) (ha : 0 < a) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g 0 < g t := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (lt_mem_nhds ha),
    self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  simp only [zero_add,smul_eq_mul] at ht
  exact sub_pos.mp (pos_of_mul_pos_right ht (inv_nonneg.mpr ht'.le))

theorem right_neg {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a 0) (ha : a < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g t < g 0 := by
  simpa only [Pi.neg_apply,neg_lt_neg_iff] using right_pos hd.neg (neg_pos.mpr ha)

theorem aim_in {i : Bool} {p v : E} (h : level i p = 0) (hv : dp (normal i p) v < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), level i (line p v t) < 0 := by
  have h' := mul_neg_of_pos_of_neg (show 0 < 8 * major i * rad i p from
    mul_pos (mul_pos (by norm_num) (major_pos i)) (rad_pos h.le)) hv
  filter_upwards [right_neg (poly_deriv h v) h'] with t ht
  rw [line_zero,(poly_sign i p).2.1.mpr h] at ht
  exact (poly_sign _ _).1.mp ht

theorem aim_out {i : Bool} {p v : E} (h : level i p = 0) (hv : 0 < dp (normal i p) v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < level i (line p v t) := by
  have h' := mul_pos (mul_pos (mul_pos (by norm_num : (0:ℝ) < 8) (major_pos i)) (rad_pos h.le)) hv
  filter_upwards [right_pos (poly_deriv h v) h'] with t ht
  rw [line_zero,(poly_sign i p).2.1.mpr h] at ht
  exact (poly_sign _ _).2.2.mp ht

end Opt
