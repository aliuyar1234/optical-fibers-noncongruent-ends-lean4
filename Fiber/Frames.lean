module

public import Fiber.Invariant

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def part (w : Phase) : Bool :=
  if Y w.1 = 0 then decide (0 < Y w.2) else decide (0 < Y w.1)

def frame (i : Bool) (p v : E) : Fiber.State :=
  ⟨sgn i * (X p - axis i),sgn i * Y p,rad i p,sgn i * X v,sgn i * Y v⟩

def state (w : Phase) : Fiber.State := frame (part w) w.1 w.2

def portEvent (w : Phase) := w.1 ∈ ends

theorem one_cell (p v : E) :
    ∃ i : Bool, ∀ t ∈ Ioo 0 (billiard.time (p,v)), line p v t ∈ cell i := by
  let S := Ioo 0 (billiard.time (p,v))
  have hs : IsPreconnected (line p v '' S) :=
    isPreconnected_Ioo.image _ (by unfold line; fun_prop)
  have he : line p v '' S ⊆ U := by
    rintro _ ⟨t,ht,rfl⟩
    exact billiard.before ht.1 ht.2
  have hd : Disjoint (cell true) (cell false) := by
    apply disjoint_left.mpr
    intro x h1 h2
    have hh := h1.1
    have hl := h2.1
    simp [sgn] at hh hl
    exact hh.not_gt hl
  rcases hs.subset_or_subset (op_cell true) (op_cell false) hd he with h|h
  · exact ⟨true,fun t ht => h (mem_image_of_mem _ ht)⟩
  · exact ⟨false,fun t ht => h (mem_image_of_mem _ ht)⟩

theorem side_index {i : Bool} {v : E} (h : 0 < sgn i * Y v) :
    decide (0 < Y v) = i := by
  cases i <;> simp [sgn] at h ⊢
  · exact h.le
  · exact h

theorem start_part {i : Bool} {p v : E}
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∈ cell i) :
    part (p,v) = i ∧ p ∈ solid i ∧ (Y p = 0 → 0 < sgn i * Y v) := by
  have hc : p ∈ solid i := (cl_solid i).mem_of_tendsto (line_start p v)
    (h.mono fun _ h => ⟨h.1.le,h.2.le⟩)
  have hy : Y p = 0 → 0 < sgn i * Y v := by
    intro hy
    obtain ⟨t,ht,ht'⟩ := (h.and self_mem_nhdsWithin).exists
    have hp := ht.1
    change 0 < sgn i * (Y p+t*Y v) at hp
    rw [hy,zero_add,mul_left_comm] at hp
    exact pos_of_mul_pos_right hp (show 0 < t from ht').le
  refine ⟨?_,hc,hy⟩
  by_cases hz : Y p = 0
  · simpa only [part,hz,ite_true] using side_index (hy hz)
  · have hs : sgn i ≠ 0 := by cases i <;> norm_num [sgn]
    simp only [part,ite_eq_right hz]
    exact side_index (lt_of_le_of_ne hc.1 (mul_ne_zero hs hz).symm)

theorem part_line {p v : E} (h : 0 < billiard.time (p,v)) :
    p ∈ solid (part (p,v)) ∧ (Y p = 0 → 0 < sgn (part (p,v)) * Y v) ∧
    part (billiard.flip (p,v)) = part (p,v) ∧
    ∀ t ∈ Ioo 0 (billiard.time (p,v)), line p v t ∈ cell (part (p,v)) := by
  obtain ⟨i,hi⟩ := one_cell p v
  obtain ⟨he,hp,hy⟩ := start_part (i := i) (p := p) (v := v)
    ((nhdsGT_basis _).eventually_iff.mpr ⟨_,h,hi⟩)
  have he' : part (billiard.flip (p,v)) = i := by
    apply (start_part (i := i) (p := billiard.hit (p,v)) (v := -v) ?_).1
    apply (nhdsGT_basis _).eventually_iff.mpr
    refine ⟨_,h,fun t ht => ?_⟩
    change line (line p v (billiard.time (p,v))) (-v) t ∈ cell i
    rw [line_rev]
    exact hi _ ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
  rw [he]
  exact ⟨hp,hy,he',hi⟩

theorem mom_frame (i : Bool) (p v : E) :
    Fiber.mom (frame i p v) = dp (angular i p) v := by
  change sgn i*(X p-axis i)*(sgn i*Y v)-sgn i*Y p*(sgn i*X v) =
    -Y p*X v+(X p-axis i)*Y v+0*Z v
  linear_combination ((X p-axis i)*Y v-Y p*X v)*(sgn_sq i)

theorem good_frame {i : Bool} {p v : E} (hp : p ∈ solid i)
    (hv : dp (angular i p) v ≠ 0) : Fiber.Good (frame i p v) := by
  refine ⟨hp.1,rad_pos hp.2,(rad_bounds hp.2).2.1,?_,by rw [mom_frame]; exact hv⟩
  change rad i p ^ 2 = (sgn i * (X p - axis i))^2 + (sgn i * Y p)^2
  rw [mul_pow,mul_pow,sgn_sq,one_mul,one_mul,rad_sq]

theorem safe_time {w : Phase} (h : safe w) : 0 < billiard.time w := h.2.2.2.2.1

theorem safe_good {w : Phase} (h : safe w) : Fiber.Good (state w) :=
  good_frame (part_line (p := w.1) (v := w.2) (safe_time h)).1 (h.2.2.2.1 _)

theorem safe_density {w : Phase} (h : safe w) : billiard.density N w ≠ 0 :=
  (billiard.density_ne N w).mpr h.2.2.2.2

theorem safe_port {w : Phase} (h : safe w) (he : portEvent w) :
    part w = true ∧ Y w.1 = 0 ∧ 0 < Y w.2 := by
  have hy := he.1
  have hu := ((plane_density (v := w.2) h.1 hy).mp (safe_density h)).2.resolve_right he.2.2.not_gt
  exact ⟨by simp [part,hy,hu],hy,hu⟩

theorem safe_side {w : Phase} (h : safe w) (hy : Y w.1 ≠ 0) :
    w.1 ∈ wall (part w) := by
  have hf := h.1.1
  rw [boundary_room] at hf
  rcases hf with he|hr|hr
  · exact (hy he.1).elim
  · have he : part w = true := by simpa only [part,ite_eq_right hy] using side_index hr.1
    rw [he]
    exact hr
  · have he : part w = false := by simpa only [part,ite_eq_right hy] using side_index hr.1
    rw [he]
    exact hr

theorem frame_chord (i : Bool) (p v : E) {t : ℝ} (ht : 0 < t) :
    Fiber.Chord (frame i p v) (frame i (line p v t) v) := by
  refine ⟨t,ht,?_,?_,rfl,rfl⟩
  · change sgn i*(X p+t*X v-axis i) = sgn i*(X p-axis i) + t*(sgn i*X v)
    ring
  · change sgn i*(Y p+t*Y v) = sgn i*Y p + t*(sgn i*Y v)
    ring

theorem height_meas : Measurable (fun w : Phase => Fiber.height (state w)) := by
  have hp : MeasurableSet {w : Phase | part w = true} := by
    have hy : Measurable (fun w : Phase => Y w.1) := measurable_fst.fst.snd
    have hv : Measurable (fun w : Phase => Y w.2) := measurable_snd.fst.snd
    have hm := measurableSet_eq_fun hy (measurable_const (a := (0:ℝ)))
    have he : {w : Phase | part w = true} =
        ({w | Y w.1 = 0} ∩ {w | 0 < Y w.2}) ∪ ({w | Y w.1 = 0}ᶜ ∩ {w | 0 < Y w.1}) := by
      ext w
      by_cases h : Y w.1 = 0 <;> simp [part,h]
    rw [he]
    exact (hm.inter (measurableSet_lt measurable_const hv)).union
      (hm.compl.inter (measurableSet_lt measurable_const hy))
  let f := fun (i : Bool) (w : Phase) => Fiber.height (frame i w.1 w.2)
  have hm (i : Bool) : Measurable (f i) := by
    have hr := (rad_cont i).measurable
    unfold f Fiber.height Fiber.mom frame X Y
    dsimp only
    fun_prop
  have he : (fun w => Fiber.height (state w)) =
      (fun w => if part w = true then f true w else f false w) := by
    funext w
    unfold state
    cases part w <;> rfl
  rw [he]
  exact Measurable.ite hp (hm true) (hm false)

end Opt
