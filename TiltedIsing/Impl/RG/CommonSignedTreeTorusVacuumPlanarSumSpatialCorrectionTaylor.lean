-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialCorrectionAllocation
public import TiltedIsing.Impl.RG.FirstSourcesGaussianBanach
import Mathlib.Tactic

/-! # Labelled Taylor coefficients of a finite correction colour datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann
open scoped ContDiff FirstSourceGaussianBanach

noncomputable local instance vacuumPlanarCorrectionTaylorRing (d : ℕ) :
    IsTopologicalRing (Algebra d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra d) inferInstance

noncomputable local instance vacuumPlanarCorrectionTaylorSMul (d : ℕ) :
    ContinuousSMul ℂ (Algebra d) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra d).norm_smul_le).continuousSMul

/-- The actual finite exterior polynomial of one correction colour
datum differentiates into the labelled allocations on its complete
children. The field factorials are part of the polynomial and the
source factorials come from the labelled Taylor convention. -/
theorem vacuumPlanarSpatial_correctionColor_taylor_eq_allocations
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A]
    {r m d : ℕ} {p : Fin 2 → ℝ × ℝ} (a : JetKernelOneStepColorDatum (r+1))
    (g : JetKernelOneStepPairingData p) (V : Finset Pt)
    (ix : Fin m ≃ JetLeg × V) (v : JetLeg × V → GeneratorSpace d)
    (e : SourceWord) (f : A → Raw) (x₀ : A) (direction : CoefficientRgEdge → A)
    (hf : ∀ n α x, AnalyticAt ℂ (fun t => f t n α x) x₀) :
    let poly (K : Fin (r+1) → Raw) :=
      let restricted := fun i => vacuumPlanarSpatialRestrict V (fun _ => K i) []
      (a.external.factorial : ℂ)⁻¹ •
        (∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → V,
          sourceRGRawColorContraction g (r+1) a restricted a.external α (Subtype.val ∘ x) •
            ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j,x j)))
    (e.length.factorial : ℂ)⁻¹ •
      iteratedFDeriv ℂ e.length (fun t => poly (fun _ => f t)) x₀ (direction ∘ e.get) =
      (e.length.factorial : ℂ)⁻¹ •
        ∑ owner : Fin e.length → Fin (r+1),
          (∏ i, ((subword e owner i).length.factorial : ℂ)) •
            poly (fun i => vacuumPlanarSpatialTaylorInput f direction x₀ (subword e owner i)) := by
  classical
  intro poly
  let C : Matrix (Fin m) (Fin m) ℂ := fun i j =>
    g.value ((ix i).1, (ix i).2.val) ((ix j).1, (ix j).2.val)
  let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
  let role := jetKernelOneStepInputRole a.selection
    (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
  let Y := (i : Fin (r+1)) → Fin (a.degree i + 2) → JetLeg × V
  let P (y : Y) :=
    let coord := fun k => y (slot.symm k).1 (slot.symm k).2
    finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
      role a.balanced (ix.symm ∘ coord) (ix.symm ∘ coord) (v ∘ coord)
  let child (K : Fin (r+1) → Raw) (y : Y) (i : Fin (r+1)) :=
    sourceRGRawMaskedInput a.family a.mask K i
      (fun j => (y i (Fin.cast (a.length i) j)).1)
      (fun j => (y i (Fin.cast (a.length i) j)).2.val)
  let B (K : Fin (r+1) → Raw) (y : Y) := ∏ i, child K y i
  let c := (∏ i, ((a.family.words i).length.factorial : ℂ))⁻¹
  have hPoly (K : Fin (r+1) → Raw) : poly K = c • ∑ y, B K y • P y :=
    (vacuumPlanarSpatial_correctionSection_colorPolynomial a g V K ix v).symm
  let b (y : Y) (t : A) := B (fun _ => f t) y
  have han (y : Y) : AnalyticAt ℂ (b y) x₀ := by
    apply Finset.univ.analyticAt_fun_prod
    intro i _
    dsimp only [child, sourceRGRawMaskedInput]
    split_ifs
    · exact hf _ _ _
    · exact analyticAt_const
  have hterm (y : Y) : AnalyticAt ℂ (fun t => b y t • P y) x₀ := by
    let L : ℂ →L[ℂ] Algebra d := (LinearMap.id.smulRight (P y)).toContinuousLinearMap
    change AnalyticAt ℂ (L ∘ b y) x₀
    exact (L.analyticAt (b y x₀)).comp (han y)
  let out (t : A) := ∑ y, b y t • P y
  have hout : AnalyticAt ℂ out x₀ :=
    Finset.univ.analyticAt_fun_sum (fun y _ => hterm y)
  have hDerivative :
      iteratedFDeriv ℂ e.length (fun t => poly (fun _ => f t)) x₀ (direction ∘ e.get) =
        c • ∑ y, iteratedFDeriv ℂ e.length (b y) x₀ (direction ∘ e.get) • P y := by
    have hp : (fun t => poly (fun _ => f t)) = fun t => c • out t :=
      funext fun t => hPoly (fun _ => f t)
    let L : Algebra d →L[ℂ] Algebra d := (c • LinearMap.id).toContinuousLinearMap
    rw [hp]
    change iteratedFDeriv ℂ e.length (L ∘ out) x₀ (direction ∘ e.get) = _
    have hL := L.iteratedFDeriv_comp_left
      (show ContDiffAt ℂ (e.length : ℕ∞ω) out x₀ from hout.contDiffAt)
      (i := e.length) le_rfl
    refine (DFunLike.congr_fun hL (direction ∘ e.get)).trans ?_
    change c • iteratedFDeriv ℂ e.length out x₀ (direction ∘ e.get) = _
    have hD : iteratedFDeriv ℂ e.length out x₀ =
        ∑ y, iteratedFDeriv ℂ e.length (fun t => b y t • P y) x₀ :=
      iteratedFDeriv_fun_sum_apply (fun y _ => (hterm y).contDiffAt)
    refine congrArg (fun Z : Algebra d => c • Z)
      ((DFunLike.congr_fun hD (direction ∘ e.get)).trans ?_)
    rw [sum_apply]
    apply Finset.sum_congr rfl
    intro y _
    let Lb : ℂ →L[ℂ] Algebra d := (LinearMap.id.smulRight (P y)).toContinuousLinearMap
    have hb := Lb.iteratedFDeriv_comp_left
      (show ContDiffAt ℂ (e.length : ℕ∞ω) (b y) x₀ from (han y).contDiffAt)
      (i := e.length) le_rfl
    exact DFunLike.congr_fun hb (direction ∘ e.get)
  let s := (e.length.factorial : ℂ)⁻¹
  let weight (owner : Fin e.length → Fin (r+1)) :=
    ∏ i, ((subword e owner i).length.factorial : ℂ)
  let T (owner : Fin e.length → Fin (r+1)) (i : Fin (r+1)) :=
    vacuumPlanarSpatialTaylorInput f direction x₀ (subword e owner i)
  have hAllocation (y : Y) :
      s * iteratedFDeriv ℂ e.length (b y) x₀ (direction ∘ e.get) =
        s * ∑ owner, weight owner * B (T owner) y :=
    vacuumPlanarSpatial_correctionInputProduct_taylor_eq_allocated a V e f x₀ direction hf
      (fun i j => y i (Fin.cast (a.length i) j))
  change s • iteratedFDeriv ℂ e.length (fun t => poly (fun _ => f t)) x₀
    (direction ∘ e.get) = s • ∑ owner, weight owner • poly (T owner)
  have hSum :
      (∑ y, s • iteratedFDeriv ℂ e.length (b y) x₀ (direction ∘ e.get) • P y) =
        s • ∑ owner, weight owner • ∑ y, B (T owner) y • P y := by
    calc
      _ = ∑ y, ∑ owner, (s * (weight owner * B (T owner) y)) • P y := by
        simp only [smul_smul, hAllocation, Finset.mul_sum, Finset.sum_smul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [Finset.smul_sum, smul_smul]
  rw [hDerivative, smul_comm s c, Finset.smul_sum, hSum, smul_comm c s]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro owner _
  rw [hPoly, smul_comm c (weight owner)]

end TiltedIsing.Impl.RG.Packet3

