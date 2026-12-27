module

public import Fiber.Body

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def ey : E := pt 0 1 0

@[simp] theorem dp_ey (v : E) : dp ey v = Y v := by
  simp [dp,ey,pt,X,Y,Z]

theorem line_start (p v : E) : Tendsto (line p v) (𝓝[>] (0:ℝ)) (𝓝 p) := by
  have hh : Continuous (line p v) := by unfold line; fun_prop
  simpa using (hh.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))

theorem side_start {i : Bool} {p v : E} (h : 0 < sgn i * Y p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < sgn i * Y (line p v t) :=
  (line_start p v).eventually ((isOpen_lt continuous_const
    (continuous_const.mul continuous_fst.snd)).eventually_mem h)

theorem plane_start {i : Bool} {p v : E} (h : Y p = 0) (hv : 0 < sgn i * Y v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < sgn i * Y (line p v t) := by
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < sgn i * (Y p+t*Y v)
  rw [h,zero_add,mul_left_comm]
  exact mul_pos ht hv

theorem position_inside {i : Bool} {p v : E} (h : level i p < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), level i (line p v t) < 0 :=
  (line_start p v).eventually ((isOpen_lt (level_cont i) continuous_const).eventually_mem h)

theorem position_outside {i : Bool} {p v : E} (h : 0 < level i p) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < level i (line p v t) :=
  (line_start p v).eventually ((isOpen_lt continuous_const (level_cont i)).eventually_mem h)

theorem wall_inside {i : Bool} {p v : E} (h : p ∈ wall i)
    (hv : dp (normal i p) v < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∈ U := by
  filter_upwards [side_start (v := v) h.1,aim_in h.2 hv] with t ht h'
  exact (on_side ht).1.mpr h'

theorem wall_outside {i : Bool} {p v : E} (h : p ∈ wall i)
    (hv : 0 < dp (normal i p) v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∉ V := by
  filter_upwards [side_start (v := v) h.1,aim_out h.2 hv] with t ht h'
  exact fun hV => h'.not_ge ((on_side ht).2.mp hV)

theorem plane_inside {i : Bool} {p v : E} (hy : Y p = 0) (h : level i p < 0)
    (hv : 0 < sgn i * Y v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∈ U := by
  filter_upwards [plane_start hy hv,position_inside (v := v) h] with t ht h'
  exact (on_side ht).1.mpr h'

theorem plane_outside {i : Bool} {p v : E} (hy : Y p = 0) (h : 0 < level i p)
    (hv : 0 < sgn i * Y v) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∉ V := by
  filter_upwards [plane_start hy hv,position_outside (v := v) h] with t ht h'
  exact fun hV => h'.not_ge ((on_side ht).2.mp hV)

theorem normal_plane {p : E} (hy : Y p = 0) (i : Bool) : Y (normal i p) = 0 := by
  change (rad i p - major i)*Y p/rad i p = 0
  rw [hy,mul_zero,zero_div]

theorem plane_closure {p : E} (h : p ∈ plane) : p ∈ closure U := by
  obtain ⟨hy,hp⟩ := h
  rcases hp.eq_or_lt with he|hl
  · let v := -normal true p + ey
    have hv : dp (normal true p) v < 0 := by
      unfold v
      rw [dp_add,dp_neg,dp_comm _ ey,dp_ey,normal_plane hy,add_zero]
      exact neg_neg_of_pos (normal_good he)
    have h1 : 0 < sgn true * Y v := by
      change 0 < (1:ℝ) * (-Y (normal true p)+1)
      rw [normal_plane hy]
      norm_num
    apply mem_closure_of_tendsto (line_start p v)
    filter_upwards [plane_start hy h1,aim_in he hv] with t ht ht'
    exact (on_side ht).1.mpr ht'
  · exact mem_closure_of_tendsto (line_start p ey)
      (plane_inside hy hl (by change (0:ℝ) < 1 * 1; norm_num))

theorem ends_closure {p : E} (h : p ∈ ends) : p ∈ closure Vᶜ := by
  obtain ⟨hy,_,hp⟩ := h
  rcases hp.eq_or_lt with he|hl
  · let v := normal false p + -ey
    have hv : 0 < dp (normal false p) v := by
      unfold v
      rw [dp_add,dp_neg,dp_comm _ ey,dp_ey,normal_plane hy,neg_zero,add_zero]
      exact normal_good he.symm
    have h1 : 0 < sgn false * Y v := by
      change 0 < (-1:ℝ) * (Y (normal false p)+ -1)
      rw [normal_plane hy]
      norm_num
    apply mem_closure_of_tendsto (line_start p v)
    filter_upwards [plane_start hy h1,aim_out he.symm hv] with t ht ht'
    exact fun hV => ht'.not_ge ((on_side ht).2.mp hV)
  · exact mem_closure_of_tendsto (line_start p (-ey))
      (plane_outside hy hl (by change (0:ℝ) < -1 * -1; norm_num))

theorem wall_closure {i : Bool} {p : E} (h : p ∈ wall i) :
    p ∈ closure U ∧ p ∈ closure Vᶜ := by
  have hn := normal_good h.2
  exact ⟨mem_closure_of_tendsto (line_start p (-normal i p))
    (wall_inside h (by rw [dp_neg]; exact neg_neg_of_pos hn)),
    mem_closure_of_tendsto (line_start p _) (wall_outside h hn)⟩

theorem V_decomp {p : E} (h : p ∈ V) :
    p ∈ U ∨ p ∈ plane ∨ p ∈ wall true ∨ p ∈ wall false := by
  rcases lt_trichotomy 0 (Y p) with hr|he|hl
  · have hs : 0 < sgn true * Y p := by simpa [sgn] using hr
    rcases ((on_side hs).2.mp h).eq_or_lt with he|hi
    · exact Or.inr (Or.inr (Or.inl ⟨hs,he⟩))
    · exact Or.inl ((on_side hs).1.mpr hi)
  · exact Or.inr (Or.inl ⟨he.symm,(on_plane he.symm).2.mp h⟩)
  · have hs : 0 < sgn false * Y p := by simpa [sgn] using hl
    rcases ((on_side hs).2.mp h).eq_or_lt with he|hi
    · exact Or.inr (Or.inr (Or.inr ⟨hs,he⟩))
    · exact Or.inl ((on_side hs).1.mpr hi)

theorem closure_U : closure U = V := by
  refine le_antisymm (closure_minimal U_sub_V cl_V) ?_
  intro p h
  rcases V_decomp h with h|h|h|h
  · exact subset_closure h
  · exact plane_closure h
  · exact (wall_closure h).1
  · exact (wall_closure h).1

theorem boundary_room : frontier billiard.U = plane ∪ (wall true ∪ wall false) := by
  change frontier U = _
  rw [frontier,closure_U,op_U.interior_eq]
  ext p
  constructor
  · exact fun h => (V_decomp h.1).resolve_left h.2
  · rintro (h|h|h)
    · exact ⟨(on_plane h.1).2.mpr h.2,(on_plane h.1).1⟩
    · exact ⟨(on_side h.1).2.mpr h.2.le,fun h' => h.2.not_lt ((on_side h.1).1.mp h')⟩
    · exact ⟨(on_side h.1).2.mpr h.2.le,fun h' => h.2.not_lt ((on_side h.1).1.mp h')⟩

theorem gate_interior {p : E} (h : p ∈ gate) : p ∈ interior V := by
  have ha := nesting h.2.le
  let W := {q | level true q < 0} ∩ {q | level false q < 0}
  have hw : IsOpen W := (isOpen_lt (level_cont true) continuous_const).inter
    (isOpen_lt (level_cont false) continuous_const)
  apply mem_interior_iff_mem_nhds.mpr
  apply Filter.mem_of_superset (hw.mem_nhds (show p ∈ W from ⟨ha,h.2⟩))
  intro q hq
  rcases le_total 0 (Y q) with hq'|hq'
  · exact Or.inl ⟨by simpa [sgn] using hq',hq.1.le⟩
  · exact Or.inr ⟨by simpa [sgn] using hq',hq.2.le⟩

theorem interior_V : interior V = U ∪ gate := by
  have ex {p : E} (hin : p ∈ interior V) (hout : p ∈ closure Vᶜ) : False := by
    rw [closure_compl] at hout
    exact hout hin
  ext p
  constructor
  · intro h
    rcases V_decomp (interior_subset h) with hU|hP|hw|hw
    · exact Or.inl hU
    · rcases lt_or_ge (level false p) 0 with h'|h'
      · exact Or.inr ⟨hP.1,h'⟩
      · exact (ex h (ends_closure ⟨hP.1,hP.2,h'⟩)).elim
    · exact (ex h (wall_closure hw).2).elim
    · exact (ex h (wall_closure hw).2).elim
  · exact fun h => h.elim (fun h => interior_maximal U_sub_V op_U h) gate_interior

theorem body_regular : closure (interior V) = V :=
  le_antisymm (closure_minimal interior_subset cl_V)
    (closure_U.ge.trans (closure_mono (interior_maximal U_sub_V op_U)))

theorem boundary_V : frontier V = ends ∪ (sheet true ∪ sheet false) := by
  rw [cl_V.frontier_eq,interior_V]
  ext p
  constructor
  · intro h
    rcases V_decomp h.1 with hU|hP|hw|hw
    · exact (h.2 (Or.inl hU)).elim
    · exact Or.inl ⟨hP.1,hP.2,le_of_not_gt fun h' => h.2 (Or.inr ⟨hP.1,h'⟩)⟩
    · exact Or.inr (Or.inl ⟨hw.1.le,hw.2⟩)
    · exact Or.inr (Or.inr ⟨hw.1.le,hw.2⟩)
  · have aux {i : Bool} (h : p ∈ sheet i) : p ∈ V \ (U ∪ gate) := by
      refine ⟨mem_V (i := i) ⟨h.1,h.2.le⟩, ?_⟩
      rintro (hu|hg)
      · rcases h.1.eq_or_lt with he|hl
        · have hz : Y p = 0 := by cases i <;> simpa [sgn] using he.symm
          exact (on_plane hz).1 hu
        · exact h.2.not_lt ((on_side hl).1.mp hu)
      · cases i
        · exact h.2.not_lt hg.2
        · exact h.2.not_lt (nesting hg.2.le)
    rintro (he|h|h)
    · exact ⟨(on_plane he.1).2.mpr he.2.1,fun h =>
        h.elim (on_plane he.1).1 (fun hh => he.2.2.not_gt hh.2)⟩
    · exact aux h
    · exact aux h

theorem wall_separation : Disjoint (sheet true) (sheet false) :=
  disjoint_left.mpr fun _ h h' => h.2.not_lt (nesting h'.2.le)

end Opt
