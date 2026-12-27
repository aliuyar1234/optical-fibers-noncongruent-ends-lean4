module

public import Fiber.Drift
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology
open scoped ENNReal

namespace Opt

abbrev D := ℝ × ℝ
abbrev E := (ℝ × ℝ) × ℝ
abbrev Phase := E × E

def line (p v : E) (t : ℝ) : E := p + t • v

@[simp] theorem line_zero (p v : E) : line p v 0 = p := by simp [line]

theorem line_line (p v : E) (t u : ℝ) :
    line (line p v t) v u = line p v (t + u) := by
  simp [line, add_smul, add_assoc]

theorem line_rev (p v : E) (t u : ℝ) :
    line (line p v t) (-v) u = line p v (t - u) := by
  simp [line, add_smul, sub_eq_add_neg, add_assoc]

@[fun_prop] theorem continuous_line {X : Type*} [TopologicalSpace X]
    {p v : X → E} {t : X → ℝ} (hp : Continuous p) (hv : Continuous v)
    (ht : Continuous t) : Continuous (fun x => line (p x) (v x) (t x)) :=
  hp.add (ht.smul hv)

@[fun_prop] theorem measurable_line {X : Type*} [MeasurableSpace X]
    {p v : X → E} {t : X → ℝ} (hp : Measurable p) (hv : Measurable v)
    (ht : Measurable t) : Measurable (fun x => line (p x) (v x) (t x)) :=
  hp.add (ht.smul hv)

structure Room where
  U : Set E
  op : IsOpen U
  bd : Bornology.IsBounded U

namespace Room

variable (R : Room)

def outside (w : Phase) : Set ℝ := {t | 0 < t ∧ line w.1 w.2 t ∉ R.U}
def time (w : Phase) : ℝ := sInf (R.outside w)
def hit (w : Phase) : E := line w.1 w.2 (R.time w)
def flip (w : Phase) : Phase := (R.hit w, -w.2)
def back (w : Phase) : Phase := (R.hit (w.1,-w.2), w.2)

theorem bdd (w : Phase) : BddBelow (R.outside w) :=
  ⟨0, fun _ h => h.1.le⟩

theorem exists_out {p v : E} (hv : v ≠ 0) : (R.outside (p,v)).Nonempty := by
  obtain ⟨C,hC⟩ := R.bd.exists_norm_le
  obtain ⟨t,ht⟩ := exists_gt (max (0 : ℝ) ((C+‖p‖)/‖v‖))
  have ht' : 0 < t := (le_max_left _ _).trans_lt ht
  have hm := (div_lt_iff₀ (norm_pos_iff.mpr hv)).mp ((le_max_right _ _).trans_lt ht)
  refine ⟨t, ht', ?_⟩
  intro hi
  have hd := norm_sub_le (p + t • v) p
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.le] at hd
  exact hm.not_ge (hd.trans (add_le_add_left (hC _ hi) _))

theorem open_segment (a b : ℝ) :
    IsOpen {w : Phase | ∀ t ∈ Icc a b, line w.1 w.2 t ∈ R.U} := by
  apply isOpen_iff_forall_mem_open.mpr
  intro w hw
  obtain ⟨u,v,hu,_,hw',ht,hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := w)) (isCompact_Icc (a := a) (b := b))
    (R.op.preimage (show Continuous (fun x : Phase × ℝ =>
      line x.1.1 x.1.2 x.2) by fun_prop))
    (by rintro ⟨i,t⟩ ⟨hi,ht⟩; change i = w at hi; subst i; exact hw t ht)
  exact ⟨u, fun i hi t h => hsub (show (i,t) ∈ u ×ˢ v from ⟨hi,ht h⟩), hu,
    hw' (mem_singleton w)⟩

theorem out_empty (w : Phase) :
    R.outside w = ∅ ↔ w.2 = 0 ∧ w.1 ∈ R.U := by
  constructor
  · intro h
    have hz : w.2 = 0 := by
      by_contra hn
      exact (R.exists_out (p := w.1) hn).ne_empty h
    refine ⟨hz, ?_⟩
    by_contra hp
    have : (1 : ℝ) ∈ R.outside w := ⟨one_pos, by simpa [line,hz] using hp⟩
    exact h.subset this
  · rintro ⟨hv,hp⟩
    exact eq_empty_iff_forall_notMem.mpr fun t ht => ht.2 (by simpa [line,hv] using hp)

theorem measurable_time : Measurable R.time := by
  apply measurable_of_Iio
  intro b
  let d := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he : R.time ⁻¹' Iio b =
      {w : Phase | w.2 = 0 ∧ w.1 ∈ R.U ∧ 0 < b} ∪
      ⋃ n : ℕ, {w : Phase | ∀ t ∈ Icc (d n) (b - d n), line w.1 w.2 t ∈ R.U}ᶜ := by
    ext w
    change sInf (R.outside w) < b ↔ _
    constructor
    · intro hw
      rcases (R.outside w).eq_empty_or_nonempty with h|h
      · rw [h, Real.sInf_empty] at hw
        exact Or.inl ⟨((R.out_empty w).mp h).1, ((R.out_empty w).mp h).2,hw⟩
      obtain ⟨t, ⟨ht, hn⟩, htb⟩ := (csInf_lt_iff (R.bdd w) h).mp hw
      obtain ⟨n,h1,h2⟩ := (show ∃ n, d n < t ∧ d n < b-t by
        obtain ⟨n,hhh⟩ := exists_nat_one_div_lt (lt_min ht (sub_pos.mpr htb))
        exact ⟨n,lt_min_iff.mp hhh⟩)
      exact Or.inr (mem_iUnion.mpr ⟨n,fun h => hn (h t ⟨h1.le, by linarith⟩)⟩)
    · rintro (⟨hv,hp,hb⟩|h)
      · rw [(R.out_empty w).mpr ⟨hv,hp⟩, Real.sInf_empty]
        exact hb
      obtain ⟨n,hn⟩ := mem_iUnion.mp h
      change ¬ ∀ t ∈ Icc (d n) (b - d n), line w.1 w.2 t ∈ R.U at hn
      push Not at hn
      obtain ⟨t,ht,hn⟩ := hn
      have hd : 0 < d n := by unfold d; positivity
      exact (csInf_le (R.bdd w) (show t ∈ R.outside w from ⟨hd.trans_le ht.1,hn⟩)).trans_lt
        (ht.2.trans_lt (sub_lt_self b hd))
  rw [he]
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun n =>
    (R.open_segment _ _).measurableSet.compl)
  exact (measurableSet_eq_fun measurable_snd measurable_const).inter
    ((measurable_fst R.op.measurableSet).inter (measurableSet_lt (measurable_const (a := (0 : ℝ))) (measurable_const (a := b))))

theorem measurable_hit : Measurable R.hit :=
  measurable_line measurable_fst measurable_snd R.measurable_time

theorem measurable_flip : Measurable R.flip :=
  R.measurable_hit.prodMk measurable_snd.neg

theorem measurable_back : Measurable R.back :=
  (R.measurable_hit.comp (measurable_fst.prodMk measurable_snd.neg)).prodMk measurable_snd

theorem before {p v : E} {t : ℝ} (ht : 0 < t) (hlt : t < R.time (p,v)) :
    line p v t ∈ R.U := by
  by_contra h
  exact hlt.not_ge (csInf_le (R.bdd (p,v)) ⟨ht,h⟩)

theorem time_pos {p v : E} (hv : v ≠ 0)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∈ R.U) : 0 < R.time (p,v) := by
  obtain ⟨d,hd,h'⟩ := (nhdsGT_basis _).eventually_iff.mp h
  apply hd.trans_le
  apply le_csInf (R.exists_out hv)
  exact fun _ ht => le_of_not_gt fun hlt => ht.2 (h' ⟨ht.1,hlt⟩)

theorem after_start {p v : E} (hp : 0 < R.time (p,v)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), line p v t ∈ R.U :=
  (nhdsGT_basis _).eventually_iff.mpr ⟨_,hp,fun _ h => R.before h.1 h.2⟩

theorem interior_pos {p v : E} (hp : p ∈ R.U) (hv : v ≠ 0) : 0 < R.time (p,v) := by
  apply R.time_pos hv
  have hc : Continuous (line p v) := by unfold line; fun_prop
  exact (hc.continuousWithinAt (x := 0)).eventually
    (R.op.eventually_mem (by simpa using hp : line p v 0 ∈ R.U))

theorem hit_mem {p v : E} (h : 0 < R.time (p,v)) : R.hit (p,v) ∈ frontier R.U := by
  have hc : Continuous (line p v) := by unfold line; fun_prop
  rw [frontier,R.op.interior_eq]
  constructor
  · have hh : MapsTo (line p v) (Ioo 0 (R.time (p,v))) R.U :=
      fun _ hh => R.before hh.1 hh.2
    exact hh.closure hc (by rw [closure_Ioo h.ne]; exact ⟨h.le,le_rfl⟩)
  · have he : (R.outside (p,v)).Nonempty := by
      by_contra! h'
      simp only [time,h',Real.sInf_empty,lt_self_iff_false] at h
    have eq : R.outside (p,v) = Ici (R.time (p,v)) ∩ line p v ⁻¹' R.Uᶜ :=
      Set.ext fun _ => ⟨fun ht => ⟨csInf_le (R.bdd _) ht,ht.2⟩,
        fun ht => ⟨h.trans_le ht.1,ht.2⟩⟩
    have hcl : IsClosed (R.outside (p,v)) := eq ▸
      isClosed_Ici.inter (R.op.isClosed_compl.preimage hc)
    exact (hcl.csInf_mem he (R.bdd _)).2

theorem out_hit {p v : E} (h : 0 < R.time (p,v)) : R.hit (p,v) ∉ R.U :=
  fun hi => (R.hit_mem h).2 (R.op.interior_eq.symm ▸ hi)

theorem time_eq {p v : E} {t : ℝ} (ht : 0 < t)
    (seg : ∀ s ∈ Ioo 0 t, line p v s ∈ R.U) (hout : line p v t ∉ R.U) :
    R.time (p,v) = t := by
  have he : t ∈ R.outside (p,v) := ⟨ht,hout⟩
  exact le_antisymm (csInf_le (R.bdd _) he)
    (le_csInf ⟨t,he⟩ fun _ h => le_of_not_gt fun h' => h.2 (seg _ ⟨h.1,h'⟩))

theorem reverse_time {p v : E} (hp : p ∉ R.U) {s : ℝ}
    (hs : 0 < s) (h : s ≤ R.time (p,v)) :
    R.time (line p v s,-v) = s := by
  apply R.time_eq hs
  · intro t ht
    rw [line_rev]
    exact R.before (sub_pos.mpr ht.2) ((sub_lt_self _ ht.1).trans_le h)
  · simpa only [line_rev,sub_self,line_zero] using hp

theorem recover {p v : E} (hp : p ∉ R.U) {s : ℝ}
    (hs : 0 < s) (h : s ≤ R.time (p,v)) :
    R.back (line p v s,v) = (p,v) := by
  simp only [back,hit,R.reverse_time hp hs h,line_rev,sub_self,line_zero]

theorem flip_time {p v : E} (hp : p ∉ R.U) (h : 0 < R.time (p,v)) :
    R.time (R.flip (p,v)) = R.time (p,v) :=
  R.reverse_time hp h le_rfl

theorem from_inside {x v : E} (hx : x ∈ R.U) (hv : v ≠ 0) :
    R.time (R.back (x,v)) = R.time (x,-v) + R.time (x,v) ∧
    R.flip (R.back (x,v)) = R.back (x,-v) ∧
    line (R.back (x,v)).1 v (R.time (x,-v)) = x := by
  have ha := R.interior_pos hx (neg_ne_zero.mpr hv)
  have hb := R.interior_pos hx hv
  have e (t : ℝ) : line (R.back (x,v)).1 v t = line x v (t - R.time (x,-v)) := by
    simp only [back,hit,line,smul_neg,sub_smul]
    abel
  have h := e (R.time (x,-v) + R.time (x,v))
  rw [add_sub_cancel_left] at h
  have hl : R.time (R.back (x,v)) = R.time (x,-v) + R.time (x,v) := by
    apply R.time_eq (p := (R.back (x,v)).1) (v := v) (add_pos ha hb)
    · intro t ht
      rcases lt_trichotomy t (R.time (x,-v)) with hlt | he | hgt
      · change line (line x (-v) (R.time (x,-v))) v t ∈ R.U
        have ee := line_rev x (-v) (R.time (x,-v)) t
        rw [neg_neg] at ee
        rw [ee]
        exact R.before (sub_pos.mpr hlt) (sub_lt_self _ ht.1)
      · rw [e,he,sub_self,line_zero]
        exact hx
      · rw [e]
        exact R.before (sub_pos.mpr hgt) (by linarith [ht.2])
    · rw [h]
      exact R.out_hit hb
  refine ⟨hl, ?_, by rw [e,sub_self,line_zero]⟩
  change (line (R.back (x,v)).1 v (R.time (R.back (x,v))),-v) = (R.hit (x,- -v),-v)
  rw [hl,h,neg_neg]
  rfl

end Room
end Opt
