-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetHistoryReadout
import TiltedIsing.Impl.Reference.GMT17PureLocalGradientPhase

/-! # Signed derivative-labelled history fibres at absolute receiving sites -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical Matrix FirstSourceGaussianBanach

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

local notation "Q[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

private theorem uvJetReceivingDegree_cast_sum
    {Q B : Type*} [Fintype Q] [AddCommMonoid B] [SMul ℂ B]
    (v : (d : ℕ) → (Fin d → JetLeg) → (Fin d → Q) → B)
    {d e : ℕ} (h : d = e) (a : (Fin e → JetLeg) → (Fin e → Q) → ℂ) :
    (∑ α : Fin d → JetLeg, ∑ x : Fin d → Q,
      a (fun i => α (Fin.cast h.symm i)) (fun i => x (Fin.cast h.symm i)) • v d α x) =
      ∑ α : Fin e → JetLeg, ∑ x : Fin e → Q, a α x • v e α x := by
  subst e
  rfl

/-- Before reading a positive-degree polynomial, collect the signed
histories at each prescribed degree, label word and site tuple. Degrees
above the grid dimension have zero exterior readout. -/
private theorem uvJetReceivingDegreeFibre_readout
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (emit : JetLeg × Q[T] → GeneratorSpace G.modes) {H : Type*} [Fintype H] (degree : H → ℕ)
    (a : (h : H) → (Fin (degree h) → JetLeg) → (Fin (degree h) → Q[T]) → ℂ) :
    let v (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) :=
      ExteriorAlgebra.ιMulti ℂ d (fun i => emit (α i, x i))
    let c (d : ℕ) (α : Fin d → JetLeg) (x : Fin d → Q[T]) :=
      ∑ h, if e : d = degree h then a h (fun i => α (Fin.cast e.symm i))
        (fun i => x (Fin.cast e.symm i)) else 0
    (∑ h, if 2 ≤ degree h then
      ∑ α, ∑ x, a h α x • v (degree h) α x else 0) =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ α, ∑ x, c (n+2) α x • v (n+2) α x := by
  intro v c
  have hcap (d : ℕ) (hd : 2 * G.modes < d) (α : Fin d → JetLeg) (x : Fin d → Q[T]) :
      v d α x = 0 := by
    apply (monomialBasis G.modes).ext_elem
    intro I
    rw [map_zero]
    have hI : I.card ≤ 2 * G.modes := I.card_le_univ.trans_eq (Fintype.card_fin _)
    exact Reference.coord_ιMulti_eq_zero_of_card_ne _ (by omega)
  let term (n : ℕ) (h : H) : Algebra G.modes :=
    ∑ α : Fin (n+2) → JetLeg, ∑ x : Fin (n+2) → Q[T],
      (if e : n+2 = degree h then a h (fun i => α (Fin.cast e.symm i))
        (fun i => x (Fin.cast e.symm i)) else 0) • v (n+2) α x
  have hfibre (n : ℕ) :
      (∑ α, ∑ x, c (n+2) α x • v (n+2) α x) = ∑ h, term n h := by
    dsimp only [c, term]
    simp only [Finset.sum_smul]
    calc
      _ = ∑ α : Fin (n+2) → JetLeg, ∑ h, ∑ x : Fin (n+2) → Q[T],
          (if e : n+2 = degree h then a h (fun i => α (Fin.cast e.symm i))
            (fun i => x (Fin.cast e.symm i)) else 0) • v (n+2) α x := by
        exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  simp_rw [hfibre]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hn : degree h - 2 ∈ Finset.range (2 * G.modes)
  · rw [Finset.sum_eq_single (degree h - 2)]
    · by_cases hd : 2 ≤ degree h
      · have e : degree h - 2 + 2 = degree h := by omega
        simp only [term, hd, ite_true, dite_eq_left e]
        exact (uvJetReceivingDegree_cast_sum v e (a h)).symm
      · simp [term, hd, show degree h - 2 + 2 ≠ degree h by omega]
    · intro n _ hne
      have e : n + 2 ≠ degree h := by omega
      simp [term, e]
    · exact fun hnot => (hnot hn).elim
  · have hz : (∑ n ∈ Finset.range (2 * G.modes), term n h) = 0 := by
      apply Finset.sum_eq_zero
      intro n hn'
      have e : n + 2 ≠ degree h := by
        intro e
        apply hn
        simpa only [← e, Nat.add_sub_cancel] using hn'
      simp [term, e]
    rw [hz]
    by_cases hd : 2 ≤ degree h
    · have he : 2 * G.modes < degree h := by simp only [Finset.mem_range, not_lt] at hn; omega
      simp only [hd, ite_true, hcap _ he, smul_zero, Finset.sum_const_zero]
    · simp only [hd, ite_false]

private theorem uvJetReceivingWord_sum_split
    {Q B : Type*} [Fintype Q] [AddCommMonoid B] (d : ℕ)
    (term : (Fin d → JetLeg × Q) → B) :
    (∑ v, term v) = ∑ α : Fin d → JetLeg, ∑ x : Fin d → Q, term (fun i => (α i, x i)) := by
  let e := Equiv.arrowProdEquivProdArrow (Fin d) (fun _ => JetLeg) (fun _ => Q)
  rw [← e.symm.sum_comp term, Fintype.sum_prod_type]
  rfl

private theorem uvJetReceivingWord_sum_split_map
    {Q : Type*} [Fintype Q] {m : ℕ} (d : ℕ)
    (coeff : (Fin d → JetLeg × Q) → ℂ) (emit emit' : JetLeg × Q → GeneratorSpace m)
    (h : ∀ v, emit' v = emit v) :
    (if 2 ≤ d then ∑ v, coeff v • ExteriorAlgebra.ιMulti ℂ d (fun i => emit' (v i)) else 0) =
    (if 2 ≤ d then ∑ α : Fin d → JetLeg, ∑ x : Fin d → Q, coeff (fun i => (α i, x i)) •
      ExteriorAlgebra.ιMulti ℂ d (fun i => emit (α i, x i)) else 0) := by
  simp only [h, uvJetReceivingWord_sum_split]

/-- At a given absolute receiving word, sum the original signed native
histories of exactly the specified degree. The retained derivative labels
are fixed before summing histories and before Fourier emission. -/
@[expose] noncomputable def physicalT3UVNativeJetHistoryFibre
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (cut : TorusFirstStepCutoff) (r : ℝ) (k d : ℕ)
    (α : Fin d → JetLeg) (x : Fin d → Q[T]) : ℂ :=
    let τ := G.flavorTwist O
    let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
    let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
      finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
    let B := B₀ * M
    let W := W₀ * M
    let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
    let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
    let lift := physicalTorusUVSiteLift cut G.twist r G.sites
    let rB := r / Real.sqrt cut.cutoff.d.val
    let rW := r * Real.sqrt cut.cutoff.d.val
    let edges := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
    let history := {h : PhysicalTorusOuterHistory edges (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
    letI : Fintype history := by unfold history PhysicalTorusOuterHistory; infer_instance
    let covariance := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    ∑ h : history, if e : d = physicalT3OuterEmittedDegree h.val then
      let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
        (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
      let p := physicalT3OuterEmittingLabel h.val
      b * ∏ i, uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
        (lift (physicalTorusOuterWordVector (p i))) (α (Fin.cast e.symm i), x (Fin.cast e.symm i))
    else 0

/-- Regroup the native connected polynomial at positive order by its
derivative-labelled receiving coordinates. Both projectors in the original
logarithm act on the emitted words. -/
theorem physicalT3_uvNativeFieldOrder_eq_derivativeHistoryFibres
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member))
    (hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member))
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T])
    (hden : ∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0)
    (cut : TorusFirstStepCutoff) (r : ℝ) (k : ℕ) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let emit (v : JetLeg × Q[T]) :=
      G.projection D 0 (G.projection O 0 (physicalT3SiteGenerator G (movingNativeChart O) v))
    let X : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge) := 0
    physicalTorusUVSiteFieldLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) -
        physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 (k+1) • 1 =
      ∑ n ∈ Finset.range (2 * G.modes), ∑ α : Fin (n+2) → JetLeg, ∑ x : Fin (n+2) → Q[T],
        physicalT3UVNativeJetHistoryFibre F β ξ hT G frame O ix cut r k (n+2) α x •
          ExteriorAlgebra.ιMulti ℂ (n+2) (fun i => emit (α i, x i)) := by
  intro D emit X
  let edges := (∅ : Finset CoefficientRgEdge).image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let H := {h : PhysicalTorusOuterHistory edges (k + 1) 1 // h.2.2.2.2 = fun _ => 0}
  letI : Fintype H := by unfold H PhysicalTorusOuterHistory; infer_instance
  let covariance := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
  let τ := G.flavorTwist O
  let q := finiteVolumeBBFGridMomentum Γ[T] τ ∘ G.grid
  let I := coefficientRgRetainedCutoffModes O 0 q
  let M := Matrix.diagonal (fun i : Fin G.modes => if i ∈ I then (1 : ℂ) else 0)
  let B₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridBlack Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
  let W₀ : Matrix (Fin m) (Fin G.modes) ℂ := fun l i =>
    finiteVolumeBBFGridWhite Γ[T] τ (finiteVolumeBBFSiteLeg Γ[T] (ix l)) (G.grid i)
  let B := B₀ * M
  let W := W₀ * M
  let C := B * Matrix.diagonal (physicalTorusUVIntegratedDiagonal G O 0) * W.transpose
  let J := uvFieldNativeSectionCompensator (sourceFastSetup frame.family frame.member) ix
  let lift := physicalTorusUVSiteLift cut G.twist r G.sites
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let degree (h : H) := physicalT3OuterEmittedDegree h.val
  let a (h : H) (α : Fin (degree h) → JetLeg) (x : Fin (degree h) → Q[T]) :=
    let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
      (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
    b * ∏ i, uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
      (lift (physicalTorusOuterWordVector (physicalT3OuterEmittingLabel h.val i))) (α i, x i)
  let grouped := ∑ h : H, if 2 ≤ degree h then
    ∑ α, ∑ x, a h α x • ExteriorAlgebra.ιMulti ℂ (degree h) (fun i => emit (α i, x i))
    else 0
  have hGrouped : grouped = _ := uvJetReceivingDegreeFibre_readout G emit degree a
  refine Eq.trans ?_ hGrouped
  refine (physicalT3_uvNativeFieldOrder_eq_derivativeHistoryWords
    F β ξ hT G frame O hp hχ ix hden cut r k).trans ?_
  unfold grouped
  apply Finset.sum_congr rfl
  intro h _
  let d := degree h
  let b := physicalT3OuterAllocatedBBFFactor F β ξ hT cut G.twist covariance
    (Fin.elim0 : Fin 0 → (∅ : Finset CoefficientRgEdge)) h.val Fin.elim0
  let p := physicalT3OuterEmittingLabel h.val
  let coeff (v : Fin d → JetLeg × Q[T]) :=
    b * ∏ i, uvFieldNativeSection_outerReceive G ix C J rB rW G.sites
      (lift (physicalTorusOuterWordVector (p i))) (v i)
  let emit' (v : JetLeg × Q[T]) :=
    G.projection D 0 (G.projection O 0 (uvFieldNativeSectionEmit G O ix (uvFieldNativeSectionVector ix v)))
  exact uvJetReceivingWord_sum_split_map d coeff emit emit' fun v =>
    congrArg (fun z => G.projection D 0 (G.projection O 0 z))
      (uvFieldNativeSection_emit_vector G O ix v)

end TiltedIsing.Impl.RG.Packet3
