module

public import Fiber.Jacobian
public import Fiber.Flux

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real
open scoped ENNReal

namespace Opt

def N (p : E) := if Y p = 0 then ey else if 0 < Y p then areaVec true p else areaVec false p
def B (p : E) := if Y p = 0 then (if level false p < 0 then (0:E) else ey)
  else if 0 < Y p then normal true p else normal false p

theorem N_meas : Measurable N := by
  have hy : Measurable Y := measurable_fst.snd
  exact Measurable.ite (measurableSet_eq_fun hy measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_const hy) (area_m true) (area_m false))

theorem B_meas : Measurable B := by
  have hy : Measurable Y := measurable_fst.snd
  exact Measurable.ite (measurableSet_eq_fun hy measurable_const)
    (Measurable.ite (measurableSet_lt (level_cont false).measurable measurable_const)
      measurable_const measurable_const)
    (Measurable.ite (measurableSet_lt measurable_const hy) (normal_m true) (normal_m false))

theorem values_wall {i : Bool} {p : E} (h : p ∈ wall i) :
    N p = areaVec i p ∧ B p = normal i p := by
  have hs := h.1
  cases i <;> simp only [sgn,Bool.false_eq_true,ite_false,ite_true,neg_one_mul,one_mul,
    neg_pos] at hs
  · simp [N,B,hs.ne,hs.not_gt]
  · simp [N,B,hs.ne',hs]

theorem values_plane {p : E} (h : Y p = 0) :
    N p = ey ∧ B p = if level false p < 0 then (0:E) else ey := by simp [N,B,h]

theorem wall_chart (i : Bool) : torus i '' angles = wall i :=
  Subset.antisymm (image_subset_iff.mpr (fun _ hu => torus_wall i hu)) (fun _ h => torus_onto h)

def roundFace (i : Bool) : Face billiard N where
  base := angles
  bm := measurableSet_Ioo.prod measurableSet_Ioc
  bb := (Metric.isBounded_Ioo _ _).prod (Metric.isBounded_Ioc _ _)
  P := torus i
  cont := (torus_smooth i).continuous
  inj := torus_inj i
  cover := by
    intro u hu
    rw [boundary_room]
    right
    cases i
    · exact Or.inr (torus_wall false hu)
    · exact Or.inl (torus_wall true hu)
  jac := by
    intro v x hx
    rw [(values_wall (torus_wall i hx)).1]
    exact torus_det _ _ _

def footprints : Set D := {u | level true (plate u) ≤ 0}

theorem continuous_plate : Continuous plate := by unfold plate pt; fun_prop

theorem footprints_meas : MeasurableSet footprints :=
  (isClosed_le ((level_cont _).comp continuous_plate) continuous_const).measurableSet

theorem plate_bounded : Bornology.IsBounded footprints := by
  refine isBounded_iff_forall_norm_le.mpr ⟨15,fun u hu => ?_⟩
  have h := level_norm (i := true) (p := plate u) hu
  simp only [plate,pt,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)] at h
  exact h

theorem plate_inj : Injective plate := by
  intro u v he
  exact Prod.ext (congrArg X he) (congrArg Z he)

def flatFace : Face billiard N where
  base := footprints
  bm := footprints_meas
  bb := plate_bounded
  P := plate
  cont := continuous_plate
  inj := plate_inj.injOn
  cover := by
    intro u hu
    rw [boundary_room]
    exact Or.inl ⟨rfl,hu⟩
  jac := by
    intro v x _
    rw [(values_plane (p := plate x.1) rfl).1]
    exact plate_det _ _

theorem round_patch (i : Bool) : (roundFace i).patch = wall i := wall_chart i

theorem flat_patch : flatFace.patch = plane := by
  ext p
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨rfl,hu⟩
  · intro hp
    have e : plate (X p,Z p) = p := Prod.ext (Prod.ext rfl hp.1.symm) rfl
    refine ⟨(X p,Z p),?_,e⟩
    change level true (plate (X p,Z p)) ≤ 0
    rw [e]
    exact hp.2

theorem no_flat_round (i : Bool) : Disjoint flatFace.patch (roundFace i).patch := by
  rw [flat_patch,round_patch]
  apply disjoint_left.mpr
  intro p h h'
  have hs := h'.1
  rw [h.1,mul_zero] at hs
  exact hs.false

theorem no_round : Disjoint (roundFace true).patch (roundFace false).patch := by
  rw [round_patch,round_patch]
  exact disjoint_left.mpr fun _ h h' => h.2.not_lt (nesting h'.2.le)

def atlas : Atlas billiard N where
  chart := ![flatFace,roundFace true,roundFace false]
  tiles := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | exact (h rfl).elim
      | exact no_flat_round true
      | exact (no_flat_round true).symm
      | exact no_flat_round false
      | exact (no_flat_round false).symm
      | exact no_round
      | exact no_round.symm
  covers := by
    intro p hp
    rw [boundary_room,← flat_patch,← round_patch,← round_patch] at hp
    rcases hp with h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  regular := N_meas

def events := atlas.flux
def step := scatter B ∘ billiard.flip

theorem trace_preserves : MeasurePreserving billiard.flip events events :=
  atlas.flip_preserving

end Opt
