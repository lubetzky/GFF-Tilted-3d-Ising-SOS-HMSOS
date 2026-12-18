-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetTestCoordinate
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetSectionTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetPin
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRoot
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry

/-! # Common translation of signed derivative-labelled history fibres -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- Regard an absorbed section receiving entry, after the native
spatial lift, as a functional on the original site space. -/
@[expose] noncomputable def uvFieldNativeSection_receiveFunctional
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (cut : TorusFirstStepCutoff) (r : ℝ) (u : JetLeg × Q[T]) :
    GeneratorSpace (Fintype.card X[T]) →ₗ[ℂ] ℂ where
  toFun v := uvFieldNativeSection_outerReceive G ix C J
    (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) G.sites
    (physicalTorusUVSiteLift cut G.twist r G.sites v) u
  map_add' v w := by
    simp [uvFieldNativeSection_outerReceive, add_mul, Finset.sum_add_distrib]
  map_smul' a v := by
    simp [uvFieldNativeSection_outerReceive, mul_assoc, Finset.mul_sum]

/-- Shifting the tested coordinates is equivalent to translating the
original site inputs, with the same absorbed section. -/
theorem uvFieldNativeSection_wordTestMap_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (C J : Matrix (Fin m) (Fin m) ℂ)
    (cut : TorusFirstStepCutoff) (r : ℝ) (t : X[T])
    {d : ℕ} (z : Fin d → JetLeg × Q[T]) :
    let s := torusFirstStepModeQuotientEquiv T t
    let recv := uvFieldNativeSection_receiveFunctional G ix C J cut r
    let p := physicalT3NativeSiteTranslate T t
    (∀ a b : JetLeg × Q[T], uvFieldNativeSection_receive ix C J (a.1, a.2+s) (b.1,b.2+s) =
      uvFieldNativeSection_receive ix C J a b) →
    (uvFieldWordTestMap recv (fun j => ((z j).1, (z j).2+s))).comp (gaussianGeneratorMap p p) =
      uvFieldWordTestMap recv z := by
  intro s recv p hReceive
  have hW (v : Fin (Fintype.card X[T]) × Fin 2) :
      gaussianGeneratorMap p p (physicalTorusOuterWordVector v) =
        physicalTorusOuterWordVector (p v.1, v.2) := by
    by_cases hv : v.2 = 0 <;> simp [physicalTorusOuterWordVector, hv]
  have hEval (v : Fin (Fintype.card X[T]) × Fin 2) (u : JetLeg × Q[T]) :
      recv (u.1,u.2+s) (gaussianGeneratorMap p p (physicalTorusOuterWordVector v)) =
        recv u (physicalTorusOuterWordVector v) := by
    rw [hW]
    exact uvFieldNativeSection_outerReceive_translate_of_receivingTranslation
      G ix C J cut r t v u hReceive
  have hWord (v : Fin (Fintype.card X[T]) × Fin 2) :
      ((uvFieldWordTestMap recv (fun j => ((z j).1, (z j).2+s))).comp (gaussianGeneratorMap p p))
        (physicalTorusOuterWordVector v) = uvFieldWordTestMap recv z (physicalTorusOuterWordVector v) := by
    funext j
    simp only [LinearMap.comp_apply, uvFieldWordTestMap, LinearMap.pi_apply]
    split <;> simp only [LinearMap.zero_apply, hEval]
  apply nativeGeneratorMap_ext
  · intro j
    simpa [physicalTorusOuterWordVector] using hWord (j, 1)
  · intro j
    simpa [physicalTorusOuterWordVector] using hWord (j, 0)

/-- On the actual native member the complete alternating derivative
fibre is fixed by common translation. An auxiliary exterior test
extracts the coordinate before the projection, so derivatives at the
same site remain independent throughout the calculation. -/
theorem physicalT3_uvNativeJetHistoryFibre_alternating_translate
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hy : hf ▸ frame.member = y) {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (r : ℝ) (hr : r ≠ 0) (k d : ℕ) (hd : 0 < d)
    (z : Fin d → JetLeg × Q[T]) (t : Q[T]) :
    let row (u : Fin d → JetLeg × Q[T]) :=
      physicalT3UVNativeJetHistoryFibre F β ξ hT G frame (P.O i y) ix (P.cut i) r k d
        (fun j => (u j).1) (fun j => (u j).2)
    physicalT3UVFieldAlternatingImageFibre row (fun j => ((z j).1, (z j).2+t)) =
      physicalT3UVFieldAlternatingImageFibre row z := by
  intro row
  let O := P.O i y
  let cut := P.cut i
  let τ := G.flavorTwist O
  let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 q
  let M := Matrix.diagonal (fun j : Fin G.modes => if j ∈ I then (1 : ℂ) else 0)
  let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l j =>
    finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid j)
  let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l j =>
    finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid j)
  let Csec := (B₀ * M) * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * (W₀ * M).transpose
  let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
  let recv := uvFieldNativeSection_receiveFunctional G ix Csec J cut r
  let C := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
  let a := (torusFirstStepModeQuotientEquiv T).symm t
  let p := physicalT3NativeSiteTranslate T a
  let z' (j : Fin d) := ((z j).1, (z j).2+t)
  have hShift : torusFirstStepModeQuotientEquiv T a = t :=
    (torusFirstStepModeQuotientEquiv T).apply_symm_apply t
  have hReceive (u v : JetLeg × Q[T]) :
      uvFieldNativeSection_receive ix Csec J (u.1,u.2+t) (v.1,v.2+t) =
        uvFieldNativeSection_receive ix Csec J u v :=
    uvFieldNativeSection_receive_translate G O ix (sourceFastSetup frame.family frame.member) u v t
  have hL : (uvFieldWordTestMap recv z').comp (gaussianGeneratorMap p p) = uvFieldWordTestMap recv z := by
    have h := uvFieldNativeSection_wordTestMap_translate G ix Csec J cut r a z
    dsimp only at h
    rw [hShift] at h
    exact h hReceive
  have hC (V : Algebra (Fintype.card X[T])) :
      gaussianCovarianceFunctional C (ExteriorAlgebra.map (gaussianGeneratorMap p p) V) =
        gaussianCovarianceFunctional C V := by
    have h := LinearMap.congr_fun (gaussianCovarianceFunctional_naturality C p p) V
    have hCov : C.submatrix p p = C :=
      physicalT3_nativeUVEffectiveSiteCovariance_translate_on_member P i y G frame hf hy r hr 0 a
    rw [hCov] at h
    exact h
  have hV := physicalT3_nativeUVBareSiteInsertion_map_translation F β hβ ξ hξ hT cut G.twist a
  have hTest : uvFieldNativeTestLog F β ξ hT cut G.twist C (uvFieldWordTestMap recv z') (k+1) =
      uvFieldNativeTestLog F β ξ hT cut G.twist C (uvFieldWordTestMap recv z) (k+1) :=
    uvFieldNativeTestLog_eq_of_transport F β ξ hT cut G.twist C _ _ _ hL hC hV (k+1)
  have hRead (w : Fin d → JetLeg × Q[T]) :
      uvFieldWordTest d (uvFieldNativeTestLog F β ξ hT cut G.twist C (uvFieldWordTestMap recv w) (k+1)) =
        ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℂ) * row (w ∘ σ) :=
    uvFieldWordTest_nativeLog_eq_historyDeterminants F β ξ hT cut G.twist C recv hd w k
  have h := congrArg (uvFieldWordTest d) hTest
  rw [hRead z', hRead z] at h
  exact congrArg (fun v : ℂ => ((d.factorial : ℂ)⁻¹) * v) h

end TiltedIsing.Impl.RG.Packet3
