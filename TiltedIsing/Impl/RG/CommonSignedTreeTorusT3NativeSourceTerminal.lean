-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceProduct
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceScale
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceReadout
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Conditional source-bearing T3 terminal estimate -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

noncomputable section

local instance nativeSourceTerminalTopRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

local instance nativeSourceTerminalTopAdd : IsTopologicalAddGroup (Algebra 2) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _ nativeSourceTerminalTopRing

local instance nativeSourceTerminalContinuousSMul : ContinuousSMul ℂ (Algebra 2) :=
  (IsBoundedSMul.of_norm_smul_le (FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le).continuousSMul

local instance nativeSourceTerminalBerezinNorm : Norm (Algebra 2 →L[ℂ] ℂ) :=
  ContinuousLinearMap.hasOpNorm (σ₁₂ := RingHom.id ℂ)

/-- Rooted source series on a common closed source polydisc, with the
signed identification to its physical value after exhausting histories. -/
@[expose] def PhysicalT3RootedSourceReadout (E : Finset CoefficientRgEdge)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (R b : ℝ) (value : CoefficientRgFiniteSource E → B) : Prop :=
  ∃ (I : (m : ℕ) → (Fin (m + 1) → E) → Type)
    (row : PhysicalT3RootedSourceIndex E I → B),
    PhysicalT3RootedSourceBudget R b row ∧
      ∀ X, ‖X‖ ≤ R → HasSum (physicalT3RootedSourceTerm row X) (value X)

private theorem PhysicalT3RootedSourceReadout.norm_le
    {E : Finset CoefficientRgEdge} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    {R b : ℝ} {value : CoefficientRgFiniteSource E → B}
    (h : PhysicalT3RootedSourceReadout E R b value) {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    ‖value X‖ ≤ b := by
  obtain ⟨_, row, hBudget, hSum⟩ := h
  exact physicalT3_rootedSourceTerm_norm_le row hBudget hX (hSum X hX)

/-- A fixed summable rooted majorant gives signed exhaustion along the
same cutoff filter as the physical order identification. Finite-subsum
bounds pass to the limit before the source amplitude is inserted. -/
theorem physicalT3_rootedSourceReadout_of_dominatedWindows
    {E : Finset CoefficientRgEdge} {I : (m : ℕ) → (Fin (m + 1) → E) → Type}
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    {L : Type*} {l : Filter L} [l.NeBot] {R b : ℝ} (hR : 0 ≤ R)
    (window : L → PhysicalT3RootedSourceIndex E I → B)
    (row : PhysicalT3RootedSourceIndex E I → B)
    (mass : PhysicalT3RootedSourceIndex E I → ℝ)
    (value : CoefficientRgFiniteSource E → B)
    (hMass : Summable (fun i => R ^ (i.1 + 1) * mass i))
    (hDominated : ∀ᶠ t in l, ∀ i, ‖window t i‖ ≤ mass i)
    (hPoint : ∀ i, Tendsto (fun t => window t i) l (𝓝 (row i)))
    (hBudget : ∀ s : Finset (PhysicalT3RootedSourceIndex E I), ∀ᶠ t in l,
      ∑ i ∈ s, R ^ (i.1 + 1) * ‖window t i‖ ≤ b)
    (hSigned : ∀ X, ‖X‖ ≤ R → Tendsto (fun t => ∑' i, physicalT3RootedSourceTerm (window t) X i)
      l (𝓝 (value X))) :
    PhysicalT3RootedSourceReadout E R b value := by
  refine ⟨I, row, physicalT3_rootedSourceBudget_of_windows window row hPoint hBudget, ?_⟩
  intro X hX
  have hTestPoint i :
      Tendsto (fun t => physicalT3RootedSourceTerm (window t) X i) l
        (𝓝 (physicalT3RootedSourceTerm row X i)) :=
    tendsto_const_nhds.smul (hPoint i)
  have hTestDominated : ∀ᶠ t in l, ∀ i, ‖physicalT3RootedSourceTerm (window t) X i‖ ≤
      R ^ (i.1 + 1) * mass i :=
    hDominated.mono fun t ht i => (physicalT3_rootedSourceTerm_norm_weight (window t) hX i).trans
      (mul_le_mul_of_nonneg_left (ht i) (pow_nonneg hR _))
  have hSum := tendsto_tsum_of_dominated_convergence hMass hTestPoint hTestDominated
  have hLimit : (∑' i, physicalT3RootedSourceTerm row X i) = value X :=
    tendsto_nhds_unique hSum (hSigned X hX)
  rw [← hLimit]
  exact (Summable.of_norm_bounded hMass (fun i => le_of_tendsto (hTestPoint i).norm
    (hTestDominated.mono fun _ ht => ht i))).hasSum

/-- Positive-source increments at each ordinary logarithm order.
The absolute mass runs over order, pinned source word and history address
at the same radius as the terminal readouts. -/
@[expose] def PhysicalT3RootedSourceOrderReadout (E : Finset CoefficientRgEdge)
    (R : ℝ) (order : CoefficientRgFiniteSource E → ℕ → ℂ) : Prop :=
  ∃ (I : (k m : ℕ) → (Fin (m + 1) → E) → Type)
    (row : (k : ℕ) → PhysicalT3RootedSourceIndex E (I k) → ℂ),
    Summable (fun i : Σ k, PhysicalT3RootedSourceIndex E (I k) =>
      R ^ (i.2.1 + 1) * ‖row i.1 i.2‖) ∧
      ∀ X, ‖X‖ ≤ R → ∀ k, HasSum (physicalT3RootedSourceTerm (row k) X) (order X k)

/-- The rooted positive-source increment together with the existing
zero-source order mass yields absolute summability of the actual orders. -/
theorem PhysicalT3RootedSourceOrderReadout.summable_of_zero
    {E : Finset CoefficientRgEdge} {R : ℝ} (hR : 0 ≤ R)
    {order : CoefficientRgFiniteSource E → ℕ → ℂ} {base : ℕ → ℂ}
    (h : PhysicalT3RootedSourceOrderReadout E R (fun X k => order X k - base k))
    (hBase : Summable (fun k => ‖base k‖))
    {X : CoefficientRgFiniteSource E} (hX : ‖X‖ ≤ R) :
    Summable (fun k => ‖order X k‖) := by
  obtain ⟨I, row, hMass, hSum⟩ := h
  let mass (i : Σ k, PhysicalT3RootedSourceIndex E (I k)) := R ^ (i.2.1 + 1) * ‖row i.1 i.2‖
  have hn (i : Σ k, PhysicalT3RootedSourceIndex E (I k)) : 0 ≤ mass i :=
    mul_nonneg (pow_nonneg hR _) (norm_nonneg _)
  obtain ⟨hFibre, hTotals⟩ := (summable_sigma_of_nonneg hn).mp hMass
  have hDiff : Summable (fun k => ‖order X k - base k‖) := by
    apply hTotals.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    exact (hSum X hX k).norm_le_of_bounded (hFibre k).hasSum
      (fun i => physicalT3_rootedSourceTerm_norm_weight (row k) hX i)
  exact (hDiff.add hBase).of_nonneg_of_le (fun _ => norm_nonneg _) fun k => by
    simpa only [sub_add_cancel] using norm_add_le (order X k - base k) (base k)

/-- The exhausted rooted readout class contains an actual nonzero
source functional on every nonempty support and positive disc. -/
theorem physicalT3_rootedSourceReadout_nonvacuous
    {E : Finset CoefficientRgEdge} (e : E) {R : ℝ} (hR : 0 < R) :
    ∃ value : CoefficientRgFiniteSource E → ℂ,
      PhysicalT3RootedSourceReadout E R R value ∧ ∃ X, ‖X‖ ≤ R ∧ value X ≠ 0 := by
  obtain ⟨row, X, value, hBudget, hX, hSum, hne⟩ := physicalT3_rootedSourceBudget_nonvacuous e hR
  classical
  let eval (Y : CoefficientRgFiniteSource E) := ∑' i, physicalT3RootedSourceTerm row Y i
  refine ⟨eval, ⟨_, row, hBudget, ?_⟩, X, hX, ?_⟩
  · intro Y hY
    have hBound (s : Finset (PhysicalT3RootedSourceIndex E (fun _ _ => Unit))) :
        ∑ i ∈ s, ‖physicalT3RootedSourceTerm row Y i‖ ≤ R := by
      refine (Finset.sum_le_sum fun i _ => ?_).trans (hBudget s)
      exact physicalT3_rootedSourceTerm_norm_weight row hY i
    exact (summable_of_sum_le (fun _ => norm_nonneg _) hBound).of_norm.hasSum
  · simpa only [eval, hSum.tsum_eq] using hne

/-- The source-bearing terminal comparison, conditional on the rooted
UV and child readouts. All physical values use the same frame, selected
indices, kinetic factors and history. The three scalar errors are the
UV difference, the regular differences and the final bounded-mode
increment. The fourth row family pays the terminal action change.
The bulk tail is read from the same response and the prefactor is
exactly the zero-source native prefactor. -/
theorem physicalT3_nativeSourceTerminal_of_rootedReadouts
    (E : Finset CoefficientRgEdge) (R : {x : ℝ // 0 < x})
    (s₀ c hi Buv Breg Bterm Bfield Btail M B Cp : ℝ)
    (hs₀ : 0 < s₀) (hc : 0 < c) (hhi : 0 ≤ hi)
    (hBuv : 0 ≤ Buv) (hBreg : 0 ≤ Breg) (hBterm : 0 ≤ Bterm) (hBfield : 0 ≤ Bfield)
    (hBtail : 0 ≤ Btail) (hCp : 0 ≤ Cp) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
      (hβ : β ∈ F.betaRange) (hξ : ξ ∈ F.parameterRange)
      {T : RGTorusShape} (hT : T ∈ F.tori)
      (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
      (frame : LastModeMovingCoordinates T G.twist)
      (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r lo : ℝ)
      (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
      (selected : Fin 2 → Fin G.modes) (Δ raw : ℂ)
      (response : CoefficientRgFiniteSourceFunctional E),
    let A := movingNativeChart O
    let J := frame.J
    let D := rgDressedFourierDispersion (sourceFastSetup frame.family frame.member)
    let scale := (T.scale : ℝ)
    let UV (Fsrc : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource Fsrc) :=
      physicalTorusCompensatedUVPolynomial F β ξ hT G frame O cut r G.sites Fsrc X
    let W Fsrc X := physicalT3NativeStoppedPolynomial G A u J selected (UV Fsrc X)
    let W₀ := W ∅ 0
    let aug₀ := grassmannScalarPart 2 W₀
    let uvOrder (Fsrc : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource Fsrc) k :=
      physicalTorusUVSiteLogOrder F β ξ hT G frame O cut r G.sites X 0 k
    let regOrder Fsrc X j k := physicalT3NativeRegularVacuumOrder G A u (UV Fsrc X) j k
    let stopOrder Fsrc X k := physicalT3NativeTerminalVacuumOrder G A u J selected (UV Fsrc X) k
    let uvErr X := (∑' k, uvOrder E X k) - (∑' k, uvOrder ∅ 0 k) - response.ultraviolet X
    let regErr j X := (∑' k, regOrder E X j k) - (∑' k, regOrder ∅ 0 j k) - response.scaleTerm j X
    let stopErr X := (∑' k, stopOrder E X k) - (∑' k, stopOrder ∅ 0 k)
    let actionErr X := physicalT3SourceStoppedAction (W E X) - physicalT3SourceStoppedAction W₀
    let wind := dyadicSourceTerm (1 / 2) c (scale * s₀)
    let stop := (s₀ * dyadicScale J) ^ (1 / 2 : ℝ)
    PhysicalT3TerminalGeometry G A u selected J lo hi →
    infraredScale A.shell 0 = s₀ →
    (∀ i, physicalTorusUVJetFactor G frame O 0 i ≠ 0) →
    R.val ≤ response.smallerRadius → response.tailConstant ≤ Btail →
    (∀ X, ‖X‖ ≤ R.val → ‖response.limit X‖ ≤ M) →
    (∀ (Fsrc : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource Fsrc),
      rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1
        (torusFirstStepProjectSources T Fsrc X) = raw * berezin 2 (W Fsrc X)) →
    PhysicalT3NativePrefactorBound T D Δ (raw * aug₀) Cp →
    ‖physicalT3SourceStoppedAction W₀‖ ≤ B →
    ∀ (hZeroOrders : Summable (fun k => ‖uvOrder ∅ 0 k‖) ∧
      (∀ j < J, Summable (fun k => ‖regOrder ∅ 0 j k‖)) ∧ Summable (fun k => ‖stopOrder ∅ 0 k‖))
      (hRootedOrderIdentification :
        PhysicalT3RootedSourceOrderReadout E R.val (fun X k => uvOrder E X k - uvOrder ∅ 0 k) ∧
        (∀ j < J, PhysicalT3RootedSourceOrderReadout E R.val
          (fun X k => regOrder E X j k - regOrder ∅ 0 j k)) ∧
        PhysicalT3RootedSourceOrderReadout E R.val (fun X k => stopOrder E X k - stopOrder ∅ 0 k))
      (hS8UV : PhysicalT3RootedSourceReadout E R.val (Buv * wind 0) uvErr)
      (hRootedRegular : ∀ j < J, PhysicalT3RootedSourceReadout E R.val (Breg * wind j) (regErr j))
      (hRootedTerminalScalar : PhysicalT3RootedSourceReadout E R.val (Bterm * stop) stopErr)
      (hRootedTerminalAction : PhysicalT3RootedSourceReadout E R.val (Bfield * stop) actionErr),
      ∀ X : CoefficientRgFiniteSource E, ‖X‖ ≤ R.val →
        ‖rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1
            (torusFirstStepProjectSources T E X) -
          Complex.exp (response.limit X) *
            rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1 (fun _ => 0)‖ ≤
          C * scale ^ (-(1 / 2) : ℝ) * hmsosCanonicalSourceNormalization T D Δ := by
  obtain ⟨Kw, hKw, hWind⟩ := physicalT3_sourceWindingBudget s₀ c hs₀ hc
  let K := Buv * Kw + Breg * Kw + Bterm * hi ^ (1 / 2 : ℝ) +
    Btail * (hi / s₀) ^ (1 / 2 : ℝ) + Bfield * hi ^ (1 / 2 : ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let C₀ := Cp * (Real.exp (M + B + K + K) * ‖(berezin 2).toContinuousLinearMap‖ * (K + K))
  have hC₀ : 0 ≤ C₀ := mul_nonneg hCp
    (mul_nonneg (mul_nonneg (Real.exp_nonneg _) (ContinuousLinearMap.opNorm_nonneg _)) (add_nonneg hK hK))
  refine ⟨C₀ + 1, by linarith, ?_⟩
  intro F β ξ hβ hξ T hT G hy frame O cut r lo u selected Δ raw response
    A J D scale UV W W₀ aug₀ uvOrder regOrder stopOrder uvErr regErr stopErr actionErr wind stop
    hGeo hScale hDet hRadius hTail hResponse hRaw hPrefactor hW₀
    hZeroOrders hRootedOrderIdentification hS8UV hRootedRegular hRootedTerminalScalar hRootedTerminalAction X hX
  have hN : 0 < scale := by dsimp [scale]; exact_mod_cast T.scale.pos
  let e := scale ^ (-(1 / 2) : ℝ)
  have he : 0 ≤ e := by positivity
  obtain ⟨hUvWind, hRegWind⟩ := hWind scale hN J
  have hStop : scale * (s₀ * dyadicScale J) ≤ hi := by
    have hs : s₀ * dyadicScale J = infraredScale A.shell J := by
      rw [← hScale, dyadicScale_eq_rpow, Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)),
        Real.rpow_natCast]
      simp [infraredScale, div_eq_mul_inv]
    rw [hs]
    exact hGeo.2.2.1
  obtain ⟨hStopPow, hTailPow⟩ := physicalT3_sourceStopScale hs₀ hN hStop
  let planar := coefficientRgSourceTruncation E response.ultraviolet response.scaleTerm J X
  let ε := uvErr X + (∑ j ∈ Finset.range J, regErr j X) + stopErr X + (planar - response.limit X)
  have hUv : ‖uvErr X‖ ≤ (Buv * Kw) * e :=
    (hS8UV.norm_le hX).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUvWind hBuv)
  have hReg : ‖∑ j ∈ Finset.range J, regErr j X‖ ≤ (Breg * Kw) * e := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j hj =>
      (hRootedRegular j (Finset.mem_range.mp hj)).norm_le hX).trans ?_)
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left hRegWind hBreg
  have ht : ‖stopErr X‖ ≤ (Bterm * hi ^ (1 / 2 : ℝ)) * e :=
    (hRootedTerminalScalar.norm_le hX).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hStopPow hBterm)
  have ha : ‖actionErr X‖ ≤ (Bfield * hi ^ (1 / 2 : ℝ)) * e :=
    (hRootedTerminalAction.norm_le hX).trans (by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hStopPow hBfield)
  have hp : ‖planar - response.limit X‖ ≤ (Btail * (hi / s₀) ^ (1 / 2 : ℝ)) * e := by
    rw [norm_sub_rev, mul_assoc]
    exact (response.infrared_tail X (hX.trans hRadius) J).trans
      (mul_le_mul hTail hTailPow (by positivity) hBtail)
  have hε : ‖ε‖ + ‖actionErr X‖ ≤ K * e := by
    refine (add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hUv hReg)) ht)) hp)) ha).trans_eq ?_
    dsimp [K]
    ring
  have hu := hRootedOrderIdentification.1.summable_of_zero R.property.le hZeroOrders.1 hX
  have hr j (hj : j < J) := (hRootedOrderIdentification.2.1 j hj).summable_of_zero
    R.property.le (hZeroOrders.2.1 j hj) hX
  have ht' := hRootedOrderIdentification.2.2.summable_of_zero R.property.le hZeroOrders.2.2 hX
  obtain ⟨hEven, hAug⟩ :=
    physicalT3_sourceStoppedAugmentation_of_orders hT G frame O cut r u J selected E X hDet hu hr ht'
  obtain ⟨hEven₀, hAug₀⟩ :=
    physicalT3_sourceStoppedAugmentation_of_orders hT G frame O cut r u J selected ∅ 0 hDet
      hZeroOrders.1 hZeroOrders.2.1 hZeroOrders.2.2
  have hd : (∏ i, physicalTorusUVJetFactor G frame O 0 i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hDet i
  have hn₀ : aug₀ ≠ 0 := by
    change grassmannScalarPart 2 (W ∅ 0) ≠ 0
    rw [hAug₀]
    exact mul_ne_zero hd (Complex.exp_ne_zero _)
  have hScalar : grassmannScalarPart 2 (W E X) = aug₀ * Complex.exp (response.limit X + ε) := by
    change grassmannScalarPart 2 (W E X) = grassmannScalarPart 2 W₀ * _
    rw [hAug, hAug₀, mul_assoc, ← Complex.exp_add]
    congr 2
    dsimp only [ε, planar, coefficientRgSourceTruncation, uvErr, regErr, stopErr]
    simp only [Finset.sum_sub_distrib]
    change (∑' k, uvOrder E X k) + (∑ j ∈ Finset.range J, ∑' k, regOrder E X j k) +
      (∑' k, stopOrder E X k) = _
    abel
  have hRaw₀ : rgBerezin F β hβ ξ hξ T hT cut.cutoff.weights G.twist hy.1 (fun _ => 0) =
      raw * berezin 2 W₀ := by
    have hZero : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0 = fun _ => 0 := by
      funext i
      simp [torusFirstStepProjectSources]
    have h := hRaw ∅ 0
    rw [hZero] at h
    exact h
  have hComp := physicalT3_sourceProductError_of_exponents hK hEven hEven₀ hn₀ hScalar
    (hRaw E X) hRaw₀ hPrefactor (hResponse X hX) hW₀ hε
  refine hComp.trans ?_
  apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he)
  unfold hmsosCanonicalSourceNormalization
  positivity

end

end TiltedIsing.Impl.RG.Packet3
