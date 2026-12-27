module

public import Fiber.Body

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

def aperture (i : Bool) : Set E := plate '' port i

theorem rad_plane {p : E} (hy : Y p = 0) (i : Bool) : rad i p = |X p - axis i| := by
  unfold rad
  rw [hy,zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq_eq_abs]

theorem right_levels {p : E} (hy : Y p = 0) (hx : 1 ≤ X p) :
    level true p = (X p - 10)^2 + Z p^2 - 16 ∧
    level false p = (X p - 10)^2 + Z p^2 - 1 := by
  have he : 0 ≤ X p := by linarith
  norm_num [level,rad_plane hy,axis,major,minor,abs_of_nonneg he,
    abs_of_nonneg (sub_nonneg.mpr hx)]
  ring

theorem left_levels {p : E} (hy : Y p = 0) (hx : X p ≤ 0) :
    level true p = (X p - -10)^2 + Z p^2 - 16 ∧
    level false p = (X p - -8)^2 + Z p^2 - 1 := by
  have he : X p - 1 ≤ 0 := by linarith
  norm_num [level,rad_plane hy,axis,major,minor,abs_of_nonpos hx,abs_of_nonpos he]
  constructor <;> ring

theorem port_meas (i : Bool) : MeasurableSet (port i) := by
  unfold port
  rw [ofPred_and]
  apply MeasurableSet.inter
  · apply measurableSet_le <;> fun_prop
  · apply measurableSet_le <;> fun_prop

theorem port_pos {a : D} (h : a ∈ port true) : 6 ≤ a.1 := by
  have h1 : (a.1-10)^2 + a.2^2 ≤ 16 := h.1
  nlinarith [sq_nonneg a.2]

theorem port_neg {a : D} (h : a ∈ port false) : a.1 ≤ -6 := by
  have h1 : (a.1- -10)^2 + a.2^2 ≤ 16 := h.1
  nlinarith [sq_nonneg a.2]

theorem plate_ends {a : D} {i : Bool} (h : a ∈ port i) :
    plate a ∈ ends ∧ decide (0 < X (plate a)) = i := by
  cases i
  · have hx : X (plate a) < 0 := lt_of_le_of_lt (port_neg (a := a) h) (by norm_num)
    obtain ⟨hl,hr⟩ := left_levels (p := plate a) rfl hx.le
    refine ⟨⟨rfl,?_,?_⟩,decide_eq_false hx.not_gt⟩
    · rw [hl]
      exact sub_nonpos.mpr h.1
    · rw [hr]
      exact sub_nonneg.mpr h.2
  · have hx : 1 ≤ X (plate a) := le_trans (by norm_num) (port_pos (a := a) h)
    obtain ⟨hl,hr⟩ := right_levels (p := plate a) rfl hx
    refine ⟨⟨rfl,?_,?_⟩,decide_eq_true (lt_of_lt_of_le one_pos hx)⟩
    · rw [hl]
      exact sub_nonpos.mpr h.1
    · rw [hr]
      exact sub_nonneg.mpr h.2

theorem ends_aperture {p : E} (h : p ∈ ends) :
    p ∈ aperture (decide (0 < X p)) := by
  have he : plate (X p,Z p) = p := Prod.ext (Prod.ext rfl h.1.symm) rfl
  refine ⟨(X p,Z p),?_,he⟩
  by_cases hx : 0 < X p
  · have hr := (rad_bounds h.2.1).1
    rw [rad_plane h.1] at hr
    simp [axis,abs_of_pos hx] at hr
    obtain ⟨hl,hu⟩ := right_levels h.1 (by linarith)
    rw [decide_eq_true hx]
    exact ⟨sub_nonpos.mp (hl ▸ h.2.1),sub_nonneg.mp (hu ▸ h.2.2)⟩
  · obtain ⟨hl,hu⟩ := left_levels h.1 (not_lt.mp hx)
    rw [decide_eq_false hx]
    exact ⟨sub_nonpos.mp (hl ▸ h.2.1),sub_nonneg.mp (hu ▸ h.2.2)⟩

theorem aperture_iff (i : Bool) (p : E) :
    p ∈ aperture i ↔ p ∈ ends ∧ decide (0 < X p) = i := by
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact plate_ends ha
  · rintro ⟨h,rfl⟩
    exact ends_aperture h

theorem partition_ends : ends = aperture true ∪ aperture false := by
  ext p
  simp only [mem_union,aperture_iff]
  cases decide (0 < X p) <;> simp

theorem port_disjoint : Disjoint (aperture true) (aperture false) :=
  disjoint_left.mpr fun p hp hn =>
    Bool.noConfusion (((aperture_iff true p).mp hp).2.symm.trans ((aperture_iff false p).mp hn).2)

theorem noncongruent :
    ¬ ∃ f : E → E, f '' aperture false = aperture true ∧
    ∀ x ∈ aperture false, ∀ y ∈ aperture false,
      dp (f x - f y) (f x - f y) = dp (x-y) (x-y) := by
  rintro ⟨f,hf,hiso⟩
  let c := pt (-10) 0 0
  have hc : c ∈ aperture false := ⟨(-10,0),by norm_num [port],rfl⟩
  have hm : f c ∈ aperture true := hf ▸ mem_image_of_mem f hc
  have bound : ∀ q ∈ aperture true, dp (f c-q) (f c-q) ≤ 16 := by
    intro q hq
    rw [← hf] at hq
    obtain ⟨p,hp,rfl⟩ := hq
    rw [hiso _ hc _ hp]
    obtain ⟨a,ha,rfl⟩ := hp
    have hh : (a.1 - -10)^2 + a.2^2 ≤ 16 := ha.1
    change (-10-a.1)*(-10-a.1) + (0-0)*(0-0) + (0-a.2)*(0-a.2) ≤ 16
    linarith
  have hl := bound (pt 6 0 0) ⟨(6,0),by norm_num [port],rfl⟩
  have hr := bound (pt 14 0 0) ⟨(14,0),by norm_num [port],rfl⟩
  obtain ⟨a,ha,he⟩ := hm
  have hh : 1 ≤ (a.1 - 10)^2 + a.2^2 := ha.2
  rw [← he] at hl hr
  simp only [dp,X,Y,Z,Prod.fst_sub,Prod.snd_sub,plate,pt] at hl hr
  linarith

end Opt
