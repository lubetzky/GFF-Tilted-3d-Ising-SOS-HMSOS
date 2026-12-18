-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartHalfSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVSeed
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartAmplitude
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic

/-! # Shell-zero chart readout of the prepared UV source difference -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical FirstSourceGaussianBanach

attribute [local instance] uvExternalTopologicalAdd uvExternalBoundedSMul uvExternalContinuousSMul

local instance uvChartPreparedUniform (n : ℕ) : IsUniformAddGroup (Algebra n) :=
  SeminormedAddCommGroup.to_isUniformAddGroup

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem uvChart_hasSum_connectedOrders
    {W : ℕ → Type*} [∀ m, Fintype (W m)]
    {F : (k m : ℕ) → W m → Type*} [∀ k m w, Fintype (F k m w)]
    {V : Type*} [AddCommGroup V] [UniformSpace V] [IsUniformAddGroup V] [T3Space V] [CompleteSpace V]
    (f : ∀ k m w, F k m w → V) (v : V) (order : ℕ → V)
    (h : HasSum (fun i : Σ m, Σ w : W m, Σ k, F k m w => f i.2.2.1 i.1 i.2.1 i.2.2.2) v)
    (hOrder : ∀ k, HasSum (fun m : ℕ => ∑ w : W m, ∑ x, f k m w x) (order k)) :
    HasSum order v := by
  let swap : (Σ k, Σ m, Σ w : W m, F k m w) ≃ (Σ m, Σ w : W m, Σ k, F k m w) :=
    ⟨fun ⟨k,m,w,x⟩ => ⟨m,w,k,x⟩, fun ⟨m,w,k,x⟩ => ⟨k,m,w,x⟩,
      by rintro ⟨k,m,w,x⟩; rfl, by rintro ⟨m,w,k,x⟩; rfl⟩
  let term (i : Σ k, Σ m, Σ w : W m, F k m w) := f i.1 i.2.1 i.2.2.1 i.2.2.2
  have h' : HasSum term v := swap.hasSum_iff.mpr h
  refine h'.sigma (g := order) fun k => ?_
  let g (i : Σ m, Σ w : W m, F k m w) := f k i.1 i.2.1 i.2.2
  have hg : Summable g := h'.summable.comp_injective (sigma_mk_injective (i := k))
  refine (hOrder k).sigma_of_hasSum (f := g) (fun m => ?_) hg
  let gₘ (i : Σ w : W m, F k m w) := f k m i.1 i.2
  have hfin := hasSum_fintype gₘ
  rw [Fintype.sum_sigma gₘ] at hfin
  exact hfin

/-- The absolute signed UV chart series reads the actual based prepared
difference on the retained grid after the half-scale carry. The scalar disc
provides the two nonzero incoming augmentations used by the restart. -/
theorem physicalT3_uvSmoothChartSeed_prepared_of_budgets
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (o : X[T] → HexCoord) (ho : ∀ q, (o q : X[T]) = q)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    {R B Bvac : ℝ} (hR : 0 < R) (hBvac : 0 ≤ Bvac) (hX : ‖X‖ ≤ R)
    (hFactor : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let A := movingNativeChart O
    let e := (fun e : E => torusFirstStepModeQuotientEquiv T
      (rgPlanarEdgeOrbit T (torusFirstStepSourceEdge e.val)).1.val.1) ∘ (Fintype.equivFin E).symm
    let row (i : PhysicalT3RootedSourceIndex E (fun _ w => PhysicalT3UVChartFibre T w)) :=
      physicalT3_uvSmoothChartRow F β ξ hT G S O cut r o i.2.1 κ ρ s hρ hs i.2.2
    let V := sourcedJetHalfCarry Γ[T] e 2 κ ρ s hκ hρ hs
      (∑' i, physicalT3RootedSourceTerm row X i)
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E
    let vac Y := physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0
    let project := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 0)
    PhysicalT3RootedSourceBudget R B row →
    (∀ Y : CoefficientRgFiniteSource E, ‖Y‖ ≤ R →
      Summable (fun k => ‖vac Y k‖) ∧ (∑' k, ‖vac Y k‖) ≤ Bvac) →
    GrassmannEven (UV 0) ∧ GrassmannEven (UV X) ∧
    grassmannScalarPart G.modes (UV 0) ≠ 0 ∧ grassmannScalarPart G.modes (UV X) ≠ 0 ∧
    ‖V‖ ≤ 2 * B ∧
    (∀ n a x, ¬Even (n+2) → sourcedJetChartDecode Γ[T] e 2 κ ρ (s/2) V n a x = 0) ∧
    project (physicalT3NativeRegularPrepared G A u (UV X) 0 -
      physicalT3NativeRegularPrepared G A u (UV 0) 0) =
      project (sourcedJetChartPolynomial Γ[T] e κ ρ (s/2) (2 * G.modes)
        (fun a x => physicalT3SiteGenerator G A (a, x)) V) := by
  intro A e row V UV vac project hBudget hDisc
  obtain ⟨hEven₀, hEven₁, hUV₀, hUV₁, _, hPrepared⟩ :=
    physicalT3_nativeSourcedUVPrepared_sub_hasSum_of_scalarDiscMass
      F β ξ hT G S O cut r u R Bvac hR hBvac hFactor hDisc X hX
  obtain ⟨_, hNorm, hEven⟩ := physicalT3_uvSmoothChartSeed_halfCarry_of_budget
    F β ξ hT G S O cut r o κ ρ s hκ hρ hs hX hBudget
  refine ⟨hEven₀, hEven₁, hUV₀, hUV₁, hNorm, hEven, ?_⟩
  let wave a x := physicalT3SiteGenerator G A (a, x)
  let read := sourcedJetChartPolynomial Γ[T] e κ ρ s (2 * G.modes) wave
  let term := physicalT3RootedSourceTerm row X
  have hRead : Continuous read :=
    sourcedJetChartPolynomial_continuous Γ[T] e κ ρ s (2 * G.modes) wave
  have hProject : Continuous project := project.toLinearMap.continuous_of_finiteDimensional
  have hChart := ((physicalT3_rootedSourceTerm_summable_norm_of_budget row hBudget hX).of_norm.hasSum.map
    read hRead).map project hProject
  let active := coefficientRgRetainedCutoffModes (physicalNativeShellChart A) 0
    (physicalT3NativeMomentum G A)
  let iEquiv := (Fintype.equivFin ↥active).symm
  let I : Fin (Fintype.card ↥active) ↪ Fin G.modes :=
    iEquiv.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hImage : Finset.univ.image I = active := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact (iEquiv j).property
    · intro hi
      exact ⟨iEquiv.symm ⟨i, hi⟩, congrArg Subtype.val (iEquiv.apply_symm_apply _)⟩
  have hSupport j : nativeAdaptedInfraredCutoff A 0 (physicalT3NativeMomentum G A (I j)) ≠ 0 := by
    have hj : I j ∈ active := (iEquiv j).property
    change I j ∈ Finset.univ.filter (fun i =>
      adaptedInfraredCutoff (physicalNativeShellChart A) 0 (physicalT3NativeMomentum G A i) ≠ 0) at hj
    simpa only [adaptedInfraredCutoff, nativeAdaptedInfraredCutoff,
      physicalNativeShellChart, infraredScale] using (Finset.mem_filter.mp hj).2
  let J := E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)
  let Fibre (k m : ℕ) (w : Fin (m+1) → E) :=
    Σ owner : Fin (m+1) → Fin (k+1),
      Σ p : {p : Fin (k+1) → TorusFirstTreesInput T J // VacuumTorusAllocationIncident w owner p},
        UVNativeTupleHistory p.val
  letI (k m : ℕ) (w : Fin (m+1) → E) : Fintype (Fibre k m w) := by
    unfold Fibre
    infer_instance
  let f (k m : ℕ) (w : Fin (m+1) → E) (i : Fibre k m w) :=
    project (read (term ⟨m,w,k,i⟩))
  let centered (Y : CoefficientRgFiniteSource E) (k : ℕ) :=
    physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites Y 0 k -
      vac Y k • (1 : Algebra G.modes)
  have hGrouped : HasSum (fun k => project (centered X (k+1) - centered 0 (k+1)))
      (project (read (∑' i, term i))) := by
    apply uvChart_hasSum_connectedOrders f _ _
    · exact hChart
    · intro k
      have hk := physicalT3_uvSmoothChart_connectedOrder_hasSum_at_amplitude
        F β ξ hT G S O cut r o ho X κ ρ s hρ hs k I hSupport
      simp only [hImage] at hk
      refine hk.congr_fun fun m => ?_
      apply Finset.sum_congr rfl
      intro w _
      simp only [Fibre, Fintype.sum_sigma, f, term, physicalT3RootedSourceTerm, row,
        map_sum, map_smul, Finset.smul_sum]
      rfl
  have hShift := (hasSum_nat_add_iff' 1).mpr hPrepared
  simp only [Finset.sum_range_one] at hShift
  have hZero : physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites X 0 0 = 0 ∧
      physicalTorusUVSiteFieldLogOrder F β ξ hT G S O cut r G.sites
        (0 : CoefficientRgFiniteSource E) 0 0 = 0 := by
    simp [physicalTorusUVSiteFieldLogOrder, firstSourceOrdinaryLogCoefficient]
  have hz (Y : CoefficientRgFiniteSource E) :
      physicalTorusUVSiteLogOrder F β ξ hT G S O cut r G.sites Y 0 0 = 0 := by
    simp [physicalTorusUVSiteLogOrder, firstSourceOrdinaryLogCoefficient]
  simp only [hZero.1, hZero.2, hz, zero_smul, sub_zero] at hShift
  rw [show project (sourcedJetChartPolynomial Γ[T] e κ ρ (s/2) (2 * G.modes) wave V) =
    project (read (∑' i, term i)) by rw [show V = _ from rfl, sourcedJetChartPolynomial_halfCarry]]
  exact (hShift.map project hProject).unique hGrouped

end TiltedIsing.Impl.RG.Packet3
