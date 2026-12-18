-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorFirstShellPairMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVOutgoingSplit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorRootedReceivingMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorQuotientHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3ScalarKineticOnsite
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3MaskedDatumJoin
import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRetainedWaves
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import Mathlib.Tactic

/-! # Squared receiving masses for the UV pair -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51 PhysicalT3Successor

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => (ℤ × ℤ) ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The black receiving entry has the opposite charged character to the
white entry. Its inverse volume comes from the emitted black site field. -/
theorem physicalT3_uvBlackReceivingCoefficient_eq_fourier
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (q : X[T]) (w : Fin 2) (x : Q[T]) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let i (χ : AddChar Q[T] ℂ) := G.grid.symm (w, χ)
    let μ (χ : AddChar Q[T] ℂ) :=
      if i χ ∈ keep O ∧ i χ ∈ keep A then (physicalTorusUVJetFactor G S O 0 (i χ))⁻¹ else 0
    physicalT3UVReceivingCoefficient G S O 0 1 q (jetBlackLabel w) x =
      (Fintype.card Q[T] : ℂ)⁻¹ *
        ∑ χ, μ χ * χ (torusFirstStepModeQuotientEquiv T q - x) := by
  intro A keep i μ
  let invJet (j : Fin G.modes) := (physicalTorusUVJetFactor G S O 0 j)⁻¹
  let R := physicalTorusFieldDiagonalScaling invJet
  let z := torusFirstStepModeQuotientEquiv T q
  let l := jetBlackLabel
  let e (v : Fin 2) (χ : AddChar Q[T] ℂ) := G.grid.symm (v, χ)
  let multiplier (v : Fin 2) (χ : AddChar Q[T] ℂ) :=
    if e v χ ∈ keep O ∧ e v χ ∈ keep A then invJet (e v χ) else 0
  have hlabel (v : Fin 2) : infraredLabelFlavor (l v) = v := by
    apply Fin.ext
    change (2*v.val) / 2 = v.val
    omega
  have hcolour (v : Fin 2) : (l v).val % 2 = 0 := by
    fin_cases v <;> decide
  have hsite (v : Fin 2) :
      physicalT3SiteGenerator G (movingNativeChart O) ((l v, JetMultiIndex.zero), z) =
        ∑ χ : AddChar Q[T] ℂ, ((Fintype.card Q[T] : ℂ)⁻¹ * χ z) • blackVector (e v χ) := by
    simp [physicalT3SiteGenerator, finiteVolumeBBFSiteField, jetLegMultiplier_zero,
      finiteVolumeBBFGridField, hlabel, hcolour, finiteVolumeBBFCharge, e, smul_smul, mul_comm]
  have hdiag (v : Fin 2) (χ : AddChar Q[T] ℂ) :
      G.projection A 0 (R (G.projection O 0 (blackVector (e v χ)))) =
        multiplier v χ • blackVector (e v χ) := by
    change finiteVolumeActiveModeProjection (keep A)
      (R (finiteVolumeActiveModeProjection (keep O) (blackVector (e v χ)))) = _
    by_cases hO : e v χ ∈ keep O <;> by_cases hA : e v χ ∈ keep A <;>
      simp [hO, hA, R, multiplier, physicalTorusFieldDiagonalScaling_black]
  have hread (v : Fin 2) (χ : AddChar Q[T] ℂ) :
      physicalT3AssignedSiteReadout G (blackVector (e v χ)) (l w) x =
        if v = w then χ (-x) else 0 := by
    simp only [physicalT3AssignedSiteReadout, blackVector, ← colorSumEquiv_inl, Pi.single_apply]
    rw [Finset.sum_eq_single (colorSumEquiv G.modes (Sum.inl (e v χ)))]
    · simp [physicalT3AssignedSlotLabel, physicalT3AssignedSlotSiteCoefficient, e, l, jetBlackLabel,
        finiteVolumeBBFCharge, Fin.ext_iff]
    · intro a _ ha
      simp [ha]
    · simp
  change physicalT3AssignedSiteReadout G (G.projection A 0 (R (G.projection O 0
    (∑ v, physicalT3SiteGenerator G (movingNativeChart O) ((l v, JetMultiIndex.zero), z))))) (l w) x = _
  simp only [hsite, map_sum, map_smul, hdiag, smul_smul]
  simp_rw [show ∀ f : Fin 2 → GeneratorSpace G.modes,
      physicalT3AssignedSiteReadout G (∑ v, f v) (l w) x =
        ∑ v, physicalT3AssignedSiteReadout G (f v) (l w) x by
    intro f
    simpa only [one_smul, one_mul] using
      physicalT3AssignedSiteReadout_sum_smul G Finset.univ (fun _ : Fin 2 => 1) f (l w) x]
  simp_rw [physicalT3AssignedSiteReadout_sum_smul, hread, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro χ _
  rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
  change (Fintype.card Q[T] : ℂ)⁻¹ * χ z * multiplier w χ * χ (-x) = _
  rw [show multiplier w χ = μ χ from rfl]
  ring

/-- For any original contracted-site mask and each pair of flavours,
the physical receiving coefficients cost their normalized squared
Fourier masses. A bound on both marginal masses of the shell covariance
then bounds the omitted as well as the retained subwindow. -/
theorem physicalT3_uvMaskedPair_mass_le_of_shellMass
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (b w : X[T]) (f g : Fin 2) (W : Finset (Q[T] × Q[T]))
    (K : Q[T] → Q[T] → ℂ) (L : ℝ)
    (hrow : ∀ i, ∑ j, ‖K i j‖ ≤ L) (hcol : ∀ j, ∑ i, ‖K i j‖ ≤ L) :
    let A := physicalNativeShellChart (movingNativeChart O)
    let keep (D : AdaptedInfraredCutoffData) :=
      coefficientRgRetainedCutoffModes D 0
        (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
    let i (v : Fin 2) (χ : AddChar Q[T] ℂ) := G.grid.symm (v, χ)
    let μ (v : Fin 2) (χ : AddChar Q[T] ℂ) :=
      if i v χ ∈ keep O ∧ i v χ ∈ keep A then (physicalTorusUVJetFactor G S O 0 (i v χ))⁻¹ else 0
    let B := physicalT3UVReceivingCoefficient G S O 0 1 b (jetBlackLabel f)
    let U := physicalT3UVReceivingCoefficient G S O 0 0 w (jetWhiteLabel g)
    (∑ p ∈ W, ‖B p.1 * K p.1 p.2 * U p.2‖) ≤
      L * ((Fintype.card Q[T] : ℝ)⁻¹ * ((∑ χ, ‖μ f χ‖ ^ 2) + ∑ χ, ‖μ g χ‖ ^ 2)) / 2 := by
  intro A keep i μ B U
  have hb (x : Q[T]) : B x = (Fintype.card Q[T] : ℂ)⁻¹ *
      ∑ χ, μ f χ * χ (torusFirstStepModeQuotientEquiv T b - x) :=
    physicalT3_uvBlackReceivingCoefficient_eq_fourier G S O b f x
  have hw (x : Q[T]) : U x = (Fintype.card Q[T] : ℂ)⁻¹ *
      ∑ χ, μ g χ * χ (x - torusFirstStepModeQuotientEquiv T w) :=
    physicalT3_uvWhiteReceivingCoefficient_eq_fourier G S O w g x
  have hB : (∑ x, ‖B x‖ ^ 2) = (Fintype.card Q[T] : ℝ)⁻¹ * ∑ χ, ‖μ f χ‖ ^ 2 := by
    simp_rw [hb]
    let e := (Equiv.neg Q[T]).trans (Equiv.addRight (torusFirstStepModeQuotientEquiv T b))
    have he (x : Q[T]) : e x = torusFirstStepModeQuotientEquiv T b - x := by
      change -x + _ = _
      abel
    simp_rw [← he]
    rw [Equiv.sum_comp e (fun x => ‖(Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ, μ f χ * χ x‖ ^ 2)]
    exact physicalT3_pairReceiving_fourier_sqMass (μ f)
  have hU : (∑ x, ‖U x‖ ^ 2) = (Fintype.card Q[T] : ℝ)⁻¹ * ∑ χ, ‖μ g χ‖ ^ 2 := by
    simp_rw [hw]
    let e := Equiv.subRight (torusFirstStepModeQuotientEquiv T w)
    have he (x : Q[T]) : e x = x - torusFirstStepModeQuotientEquiv T w := rfl
    simp_rw [← he]
    rw [Equiv.sum_comp e (fun x => ‖(Fintype.card Q[T] : ℂ)⁻¹ * ∑ χ, μ g χ * χ x‖ ^ 2)]
    exact physicalT3_pairReceiving_fourier_sqMass (μ g)
  rw [mul_add, ← hB, ← hU]
  exact physicalT3_maskedPair_mass_le_of_squares W B U K L hrow hcol

/-- The half-radius reserve makes the paired UV receiving-window bound
independent of quotient volume. The covariance budget is paid once
for the pair, including when the window is an omitted complement. -/
theorem physicalT3_uvMaskedPair_mass_le_of_jetReserve
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (b w : X[T]) (f g : Fin 2) (W : Finset (Q[T] × Q[T]))
    (K : Q[T] → Q[T] → ℂ) (L : ℝ)
    (hrow : ∀ i, ∑ j, ‖K i j‖ ≤ L) (hcol : ∀ j, ∑ i, ‖K i j‖ ≤ L)
    (hd : ∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2) :
    let B := physicalT3UVReceivingCoefficient G S O 0 1 b (jetBlackLabel f)
    let U := physicalT3UVReceivingCoefficient G S O 0 0 w (jetWhiteLabel g)
    (∑ p ∈ W, ‖B p.1 * K p.1 p.2 * U p.2‖) ≤ 4 * L := by
  intro B U
  let A := physicalNativeShellChart (movingNativeChart O)
  let keep (D : AdaptedInfraredCutoffData) :=
    coefficientRgRetainedCutoffModes D 0
      (finiteVolumeBBFGridMomentum Γ[T] (G.flavorTwist D) ∘ G.grid)
  let i (v : Fin 2) (χ : AddChar Q[T] ℂ) := G.grid.symm (v, χ)
  let μ (v : Fin 2) (χ : AddChar Q[T] ℂ) :=
    if i v χ ∈ keep O ∧ i v χ ∈ keep A then (physicalTorusUVJetFactor G S O 0 (i v χ))⁻¹ else 0
  let N := (Fintype.card Q[T] : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hμ (v : Fin 2) (χ : AddChar Q[T] ℂ) : ‖μ v χ‖ ≤ 2 := by
    unfold μ
    split
    · exact physicalTorusUVJetFactor_inv_norm_le_of_reserve G S O 0 (i v χ) (hd (i v χ))
    · simp
  have hs (v : Fin 2) : (∑ χ, ‖μ v χ‖ ^ 2) ≤ N * 4 := by
    calc
      _ ≤ ∑ _χ : AddChar Q[T] ℂ, (2 : ℝ) ^ 2 :=
        Finset.sum_le_sum fun χ _ => pow_le_pow_left₀ (norm_nonneg _) (hμ v χ) _
      _ = _ := by norm_num [N, nsmul_eq_mul]
  have hL : 0 ≤ L := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hrow 0)
  calc
    _ ≤ L * (N⁻¹ * ((∑ χ, ‖μ f χ‖ ^ 2) + ∑ χ, ‖μ g χ‖ ^ 2)) / 2 :=
      physicalT3_uvMaskedPair_mass_le_of_shellMass G S O b w f g W K L hrow hcol
    _ ≤ L * (N⁻¹ * (N*4 + N*4)) / 2 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add (hs f) (hs g))
          (inv_nonneg.mpr hN.le)) hL) (by norm_num)
    _ = _ := by
      field_simp [hN.ne']
      ring

/-- For the original native first-shell covariance, the two marginal
masses needed by the masked pair estimate follow from the same shell
budget. The bound holds at every contracted-site window, including
the complement after the short-length restriction. -/
theorem physicalT3_uvMaskedPair_mass_le_of_shellBounds
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (V : JetKernel (movingNativeChart O).shell.p) (b w : X[T]) (f g : Fin 2)
    (W : Finset (Q[T] × Q[T])) {κ c₁ cΓ : ℝ} (hκ : 0 ≤ κ) (hc₁ : 0 ≤ c₁)
    (hd : ∀ i, ‖physicalTorusUVJetFactor G S O 0 i - 1‖ ≤ 1/2)
    (hm : jetWickAdaptedRadius (physicalNativeShellChart (movingNativeChart O)) 0 < Real.pi)
    (hg : SourceRGShellBounds (physicalNativeShellChart (movingNativeChart O)) 0 κ c₁ cΓ
      (PhysicalT2BulkHistory.shells (movingNativeChart O) V 0)) :
    let A := movingNativeChart O
    let K (x y : Q[T]) := quotientShellPairing G A V 0
      ((jetBlackLabel f, JetMultiIndex.zero), x) ((jetWhiteLabel g, JetMultiIndex.zero), y)
    let B := physicalT3UVReceivingCoefficient G S O 0 1 b (jetBlackLabel f)
    let U := physicalT3UVReceivingCoefficient G S O 0 0 w (jetWhiteLabel g)
    let s := infraredScale (physicalNativeShellChart A).shell 0
    (∑ p ∈ W, ‖B p.1 * K p.1 p.2 * U p.2‖) ≤ 4 * (c₁ / s) := by
  intro A K B U s
  let bl := (jetBlackLabel f, JetMultiIndex.zero)
  let wl := (jetWhiteLabel g, JetMultiIndex.zero)
  let h := (PhysicalT2BulkHistory.state A V 0).1
  have he (x y : Q[T]) : K x y =
      physicalTorusPairing Γ[T] (G.flavorTwist A) A 0 h (bl, x) (wl, y) :=
    physicalT3_quotientShellPairing_eq_physicalPairing G A V 0
      (f, JetMultiIndex.zero, x) (g, JetMultiIndex.zero, y)
  have hcol (y : Q[T]) : (∑ x, ‖K x y‖) ≤ c₁ / s := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x => ‖K x y‖)]
    have hbound := physicalT3_mixedReceiving_lineMass_le_of_shellBounds G A 0 h 0
      κ c₁ cΓ hc₁ hm hg bl wl false false y
    have hz : JetMultiIndex.zero.order = 0 := rfl
    simp only [bl, wl, Bool.false_eq_true, ite_false, one_mul, norm_one, hz,
      Nat.add_zero, pow_zero, mul_one] at hbound
    apply le_trans _ hbound
    apply Finset.sum_le_sum
    intro x _
    change ‖K (x + y) y‖ ≤ _
    rw [he]
    exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  have hrow (x : Q[T]) : (∑ y, ‖K x y‖) ≤ c₁ / s := by
    let e := (Equiv.neg Q[T]).trans (Equiv.addRight x)
    have hentry (y : Q[T]) : K x y = K (e y) 0 := by
      have ht := physicalT3_quotientShellPairing_translate G A V 0 bl wl (x - y) 0 y
      have he' : e y = x - y := by
        change -y + x = x - y
        abel
      rw [he']
      simpa only [K, bl, wl, sub_add_cancel, zero_add] using ht
    simp_rw [hentry]
    rw [Equiv.sum_comp e (fun y => ‖K y 0‖)]
    exact hcol 0
  exact physicalT3_uvMaskedPair_mass_le_of_jetReserve G S O b w f g W K (c₁ / s) hrow hcol hd

end TiltedIsing.Impl.RG.Packet3
