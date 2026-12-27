module

public import Fiber.Slicing
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option warningAsError true

open MeasureTheory Set Filter Function Topology Real

namespace Opt

theorem start_radius (x : ℝ) (hx : x ∈ Icc (11:ℝ) 12) : (x,0) ∈ port true := by
  change (x-10)^2 + (0:ℝ)^2 ≤ 16 ∧ 1 ≤ (x-10)^2 + (0:ℝ)^2
  constructor <;> nlinarith [hx.1,hx.2]

theorem constant_from_right {g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a 0)
    (h0 : g 0 = 0) (h : ∀ᶠ t in 𝓝[>] (0:ℝ), g t = 0) : a = 0 := by
  have ha := inward_derivative h0 hd.hasDerivWithinAt (h.mono fun _ e => e.ge)
  have hb : 0 ≤ -a :=
    inward_derivative (g := fun t => -g t) (by simp [h0]) hd.neg.hasDerivWithinAt
      (h.mono fun t e => by simp [e])
  exact le_antisymm (neg_nonneg.mp hb) ha

theorem no_product (f : E → E)
    (h0 : ∀ u ∈ port true, f (u,0) = plate u)
    (hd : ∀ u ∈ port true, DifferentiableAt ℝ f (u,0))
    (hcont : ContinuousAt (fderiv ℝ f) (pt 11 0 0))
    (hv : ∀ u ∈ port true, ∀ᶠ t in 𝓝[>] (0:ℝ), f (u,t) ∈ V)
    (hw : ∀ᶠ t in 𝓝[>] (0:ℝ), f (pt 11 0 t) ∈ sheet true ∪ sheet false) :
    ¬ Surjective (fderiv ℝ f (pt 11 0 0)) := by
  let p := pt 11 0 0
  let A := fderiv ℝ f p
  let ex := pt 1 0 0
  let ez := pt 0 0 1
  let H := fun x t : ℝ => f (pt x 0 t)
  let d := fun x : ℝ => Y (fderiv ℝ f (pt x 0 0) ez)
  have c1 : Y (A ez) = 0 := by
    apply rim_obstruction H d
    · exact fun x hx => h0 _ (start_radius x hx)
    · intro x hx
      exact ((hd _ (start_radius x hx)).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    · exact fun x hx => hv _ (start_radius x hx)
    · intro x hx
      have hh := (hd _ (start_radius x hx)).hasFDerivAt.fst.snd
      have hc : HasDerivAt (fun t : ℝ => pt x 0 t) ez 0 :=
        HasDerivAt.prodMk (hasDerivAt_const (0:ℝ) ((x,0):D)) (hasDerivAt_id' 0)
      exact (hh.comp_hasDerivAt 0 hc).hasDerivWithinAt
    · have hline : Continuous (fun x : ℝ => pt x 0 0) := by unfold pt; fun_prop
      have hu := hcont.comp (f := fun x : ℝ => pt x 0 0) (x := 11) hline.continuousAt
      exact (hu.clm_apply (continuousAt_const (y := ez))).fst.snd.continuousWithinAt
    · exact hw
  have ha := hd _ (start_radius 11 (by norm_num))
  have hbase : Y (f p) = 0 := by
    rw [show f p = _ from h0 _ (start_radius 11 (by norm_num))]
    rfl
  have tangent (v : E) (hh : ∀ᶠ t in 𝓝[>] (0:ℝ), Y (f (line p v t)) = 0) :
      Y (A v) = 0 := by
    have hc : HasDerivAt (line p v) v 0 := by
      have hc := ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
      rw [one_smul] at hc
      exact hc
    exact constant_from_right (g := fun t => Y (f (line p v t)))
      (ha.hasFDerivAt.fst.snd.comp_hasDerivAt_of_eq 0 hc (line_zero p v).symm)
      (by rw [line_zero]; exact hbase) hh
  have cx : Y (A ex) = 0 := by
    apply tangent
    refine (nhdsGT_basis _).eventually_iff.mpr ⟨1,one_pos,fun t ht => ?_⟩
    have hu := start_radius (11+t) ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have he : line p ex t = pt (11+t) 0 0 := by simp [p,ex,pt,line]
    rw [he,show f (pt (11+t) 0 0) = _ from h0 _ hu]
    rfl
  have cy : Y (A ey) = 0 := by
    apply tangent
    refine (nhdsGT_basis _).eventually_iff.mpr ⟨1,one_pos,fun t ht => ?_⟩
    have hu : ((11,t) : D) ∈ port true := by
      change ((11:ℝ)-10)^2+t^2 ≤ 16 ∧ 1 ≤ ((11:ℝ)-10)^2+t^2
      constructor <;> nlinarith [ht.1,ht.2]
    have he : line p ey t = pt 11 t 0 := by simp [p,ey,pt,line]
    rw [he,show f (pt 11 t 0) = _ from h0 _ hu]
    rfl
  intro hs
  obtain ⟨v,hv⟩ := hs ey
  have he : v = X v • ex + Y v • ey + Z v • ez := by
    ext <;> simp [X,Y,Z,ex,ey,ez,pt]
  have h1 : Y (A v) = 1 := congrArg Y hv
  rw [he,map_add,map_add,map_smul,map_smul,map_smul] at h1
  change X v * Y (A ex) + Y v * Y (A ey) + Z v * Y (A ez) = 1 at h1
  rw [cx,cy,c1] at h1
  simp at h1

end Opt
