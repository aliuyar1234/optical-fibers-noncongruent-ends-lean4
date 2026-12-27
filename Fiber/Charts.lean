module

public import Fiber.Sphere

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology
open scoped ENNReal

namespace Opt

def tube (P : D → E) (v : E) (x : E) : E := line (P x.1) v x.2

/-- A boundary parametrization. The vector N includes the local area factor. -/
structure Face (R : Room) (N : E → E) where
  base : Set D
  bm : MeasurableSet base
  bb : Bornology.IsBounded base
  P : D → E
  cont : Continuous P
  inj : InjOn P base
  cover : MapsTo P base (frontier R.U)
  jac : ∀ v (x : E), x.1 ∈ base → ∃ A : E →L[ℝ] E,
    HasFDerivAt (tube P v) A x ∧ |A.det| = |dp (N (P x.1)) v|

namespace Face
variable {R : Room} {N : E → E} (C : Face R N)

def patch : Set E := C.P '' C.base

def surface : Measure E := ((volume : Measure D).restrict C.base).map C.P

def domain (v : E) : Set E :=
  {x | x.1 ∈ C.base ∧ 0 < x.2 ∧ x.2 < R.time (C.P x.1,v)}

def layer (v : E) : Set E := {x | x ∈ R.U ∧ R.hit (x,-v) ∈ C.patch}

theorem domain_measurable (v : E) : MeasurableSet (C.domain v) :=
  (measurable_fst C.bm).inter ((measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd
      (R.measurable_time.comp ((C.cont.measurable.comp measurable_fst).prodMk measurable_const))))

theorem out {a : D} (ha : a ∈ C.base) : C.P a ∉ R.U :=
  fun hi => (C.cover ha).2 (R.op.interior_eq.symm ▸ hi)

theorem inverse {v x : E} (hx : x ∈ C.domain v) :
    R.back (tube C.P v x,v) = (C.P x.1,v) :=
  R.recover (C.out hx.1) hx.2.1 hx.2.2.le

theorem tube_inj (v : E) : InjOn (tube C.P v) (C.domain v) := by
  intro x hx y hy h
  have he : x.1 = y.1 := by
    apply C.inj hx.1 hy.1
    have hh := C.inverse hx
    rw [h,C.inverse hy] at hh
    exact (congrArg Prod.fst hh).symm
  have h1 : R.time (tube C.P v x,-v) = x.2 :=
    R.reverse_time (C.out hx.1) hx.2.1 hx.2.2.le
  have h2 : R.time (tube C.P v y,-v) = y.2 :=
    R.reverse_time (C.out hy.1) hy.2.1 hy.2.2.le
  rw [h,h2] at h1
  exact Prod.ext he h1.symm

theorem image_domain {v : E} (hv : v ≠ 0) : tube C.P v '' C.domain v = C.layer v := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨R.before hu.2.1 hu.2.2, u.1,hu.1, (congrArg Prod.fst (C.inverse hu)).symm⟩
  · rintro ⟨hx,a,ha,he⟩
    obtain ⟨ht,_,hp⟩ := R.from_inside hx hv
    change C.P a = (R.back (x,v)).1 at he
    refine ⟨(a,R.time (x,-v)),⟨ha,R.interior_pos hx (neg_ne_zero.mpr hv),?_⟩,?_⟩
    · change R.time (x,-v) < R.time (C.P a,v)
      rw [he]
      exact ht.symm ▸ lt_add_of_pos_right _ (R.interior_pos hx hv)
    · change line (C.P a) v (R.time (x,-v)) = x
      rw [he]
      exact hp

theorem patch_m : MeasurableSet C.patch := C.bm.image_of_measurable_injOn C.cont.measurable C.inj

theorem layer_m (v : E) : MeasurableSet (C.layer v) :=
  R.op.measurableSet.inter ((R.measurable_hit.comp
    (measurable_id.prodMk measurable_const)) C.patch_m)

instance finite_surface : IsFiniteMeasure C.surface := by
  have : IsFiniteMeasure ((volume : Measure D).restrict C.base) :=
    isFiniteMeasure_restrict.mpr C.bb.measure_lt_top.ne
  unfold surface
  infer_instance

local instance haar2 : (volume : Measure D).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)

local instance haar3 : (volume : Measure E).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure D) (volume : Measure ℝ)

theorem integral_domain (v : E) (f : D → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x in C.domain v, f x.1 =
      ∫⁻ a in C.base, f a * ENNReal.ofReal (R.time (C.P a,v)) := by
  rw [← lintegral_indicator (C.domain_measurable v),← lintegral_indicator C.bm]
  change ∫⁻ x, (C.domain v).indicator (fun z => f z.1) x
      ∂(volume : Measure D).prod (volume : Measure ℝ) = _
  rw [lintegral_prod _ (((show Measurable (fun z : E => f z.1) from hf.comp measurable_fst)).indicator
    (C.domain_measurable v)).aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun a => ?_)
  by_cases ha : a ∈ C.base
  · rw [indicator_of_mem ha]
    have eq : (fun t => (C.domain v).indicator (fun z => f z.1) (a,t)) =
        (Ioo 0 (R.time (C.P a,v))).indicator (fun _ => f a) := by
      ext t
      simp only [indicator,domain,mem_ofPred,ha,true_and,mem_Ioo]
    dsimp only
    rw [eq,lintegral_indicator measurableSet_Ioo,setLIntegral_const,Real.volume_Ioo,sub_zero]
  · simp [indicator,domain,ha]

theorem formula (hN : Measurable N) {v : E} (hv : v ≠ 0)
    {g : Phase → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in C.layer v, g (R.back (x,v)) =
      ∫⁻ p, (ENNReal.ofReal |dp (N p) v| * g (p,v)) *
        ENNReal.ofReal (R.time (p,v)) ∂C.surface := by
  let f := fun p : E => ENNReal.ofReal |dp (N p) v| * g (p,v)
  have hf : Measurable f := ((continuous_abs.measurable.comp (measurable_dp hN (measurable_const (a := v)))).ennreal_ofReal).mul
    (hg.comp (measurable_id.prodMk measurable_const))
  have hm : Measurable (fun p : E => f p * ENNReal.ofReal (R.time (p,v))) :=
    hf.mul (R.measurable_time.comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
  rw [surface,lintegral_map hm C.cont.measurable,← C.integral_domain v (fun a => f (C.P a))
    (hf.comp C.cont.measurable),← C.image_domain hv]
  have hderiv (x : E) (hx : x ∈ C.domain v) :
      HasFDerivAt (tube C.P v) (fderiv ℝ (tube C.P v) x) x ∧
        |(fderiv ℝ (tube C.P v) x).det| = |dp (N (C.P x.1)) v| := by
    obtain ⟨A,hA,h⟩ := C.jac v x hx.1
    rw [hA.fderiv]
    exact ⟨hA,h⟩
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (C.domain_measurable v)
    (fun x hx => (hderiv x hx).1.hasFDerivWithinAt) (C.tube_inj v)]
  apply setLIntegral_congr_fun (C.domain_measurable v)
  intro x hx
  dsimp only
  rw [(hderiv x hx).2,C.inverse hx]

end Face

structure Atlas (R : Room) (N : E → E) where
  chart : Fin 3 → Face R N
  tiles : Pairwise (fun i j => Disjoint (chart i).patch (chart j).patch)
  covers : ∀ p ∈ frontier R.U, ∃ i, p ∈ (chart i).patch
  regular : Measurable N

namespace Atlas
variable {R : Room} {N : E → E} (A : Atlas R N)

def sigma : Measure E := Measure.sum (fun i => (A.chart i).surface)

instance finite_sigma : IsFiniteMeasure A.sigma := by
  unfold sigma
  infer_instance

theorem formula {v : E} (hv : v ≠ 0) {g : Phase → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in R.U, g (R.back (x,v)) =
      ∫⁻ p, (ENNReal.ofReal |dp (N p) v| * g (p,v)) *
        ENNReal.ofReal (R.time (p,v)) ∂A.sigma := by
  have he : R.U = ⋃ i, (A.chart i).layer v := by
    ext x
    rw [mem_iUnion]
    refine ⟨fun hx => ?_,fun ⟨_,h⟩ => h.1⟩
    obtain ⟨i,hi⟩ := A.covers _ (R.hit_mem (R.interior_pos hx (neg_ne_zero.mpr hv)))
    exact ⟨i,hx,hi⟩
  have hd : Pairwise (fun i j => Disjoint ((A.chart i).layer v) ((A.chart j).layer v)) :=
    fun _ _ h => disjoint_left.mpr fun _ hi hj => disjoint_left.mp (A.tiles h) hi.2 hj.2
  rw [he,lintegral_iUnion (fun i => (A.chart i).layer_m v) hd,sigma,lintegral_sum_measure]
  exact tsum_congr fun i => (A.chart i).formula A.regular hv hg

end Atlas
end Opt
