-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinTrack
public import TiltedIsing.Impl.RG.DensityTransferEarlierJoinCarryRead
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferSupportAssembly
import all TiltedIsing.Impl.Reference.PositionMaskedReads
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedSeries
import all TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferMassRead

/-! # Signed reads for the iterated earlier-join family -/

@[expose] public section

open Filter MeasureTheory PowerSeries
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- Evaluate the positioned joint word at its two ordered transfers. -/
noncomputable def earlierJoinEval (w : Window) {m : ℕ} (q : Fin m → ℤ × ℤ)
    (a : NativeEarlierJoinWord m) : Alg (irDim (packet7InitialRadius w.D) w.L) :=
  finiteWindowTransferWord w a.colors a.dirs q a.measure

private theorem earlierJoin_finite_variation (w : Window) {m : ℕ} {I : Type}
    (row : I → NativeEarlierJoinWord m) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    (hMass : nativeEarlierJoinFamilyMass row (packet7InitialRadius w.D / 2 * w.L) κ ρ R < ⊤)
    (a : I) : IsFiniteMeasure (row a).measure.variation := by
  apply isFiniteMeasure_variation_of_nativeJetMass_lt_top
    (packet7InitialRadius w.D / 2 * w.L) κ ρ R R hκ hρ hR
    (row a).positive (row a).dirs (row a).measure
  rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R * (packet7InitialRadius w.D / 2 * w.L))] at hMass
  exact (ENNReal.le_tsum a).trans_lt hMass

private theorem earlierJoin_summable_coord (w : Window) {m : ℕ} {I : Type}
    (row : I → NativeEarlierJoinWord m) (q : Fin m → ℤ × ℤ) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hR : 0 < R)
    [Fact (0 < R * (packet7InitialRadius w.D / 2 * w.L))]
    (hMass : nativeEarlierJoinFamilyMass row (packet7InitialRadius w.D / 2 * w.L) κ ρ R < ⊤)
    (u : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hu : u.Nonempty) :
    Summable fun a => ‖(basis _).coord u (earlierJoinEval w q (row a))‖ := by
  letI (a : I) : IsFiniteMeasure (row a).measure.variation :=
    earlierJoin_finite_variation w row κ ρ R hκ hρ hR hMass a
  rw [nativeEarlierJoinFamilyMass, nativeJetFamilyMassAt,
    dite_eq_left (Fact.out : 0 < R * (packet7InitialRadius w.D / 2 * w.L))] at hMass
  obtain ⟨E, hE, hBound⟩ := finiteWindowTransferWord_coord_envelope_of_mass w
    (fun a => (row a).degree) κ ρ R R hκ hρ hR u hu
    (fun a => (row a).colors) (fun a => (row a).dirs) (fun a => (row a).dirs_length)
    (fun a => (row a).measure) hMass
  exact tsum_enorm_ne_top_iff_summable_norm.mp
    ((ENNReal.tsum_le_tsum (hBound q)).trans_lt hE).ne

private abbrev earlierJoinOrderLabel {H I : Type} (row : H → NativeEarlierJoinWord 2)
    (ordinary : I → NativeEarlierJoinWord 0) : ℕ → Type
  | 0 => Σ a : H, Unit ⊕ NativePositionProperUnarySubset (row a).colors
  | r+1 => Σ a : H, Σ p : Fin (r+1) → I,
      NativePositionRetainedSubset
        (fun k => (earlierJoinWords (row a) ordinary p k).degree)
        (fun k => (earlierJoinWords (row a) ordinary p k).colors)

private def earlierJoinOrderEquiv {H I : Type} (row : H → NativeEarlierJoinWord 2)
    (ordinary : I → NativeEarlierJoinWord 0) :
    (Σ a : H, earlierJoinChildren ordinary (row a)) ≃
      (Σ r, earlierJoinOrderLabel row ordinary r) where
  toFun
    | ⟨a, .inl b⟩ => ⟨0, a, b⟩
    | ⟨a, .inr ⟨n, p, K⟩⟩ => ⟨n+1, a, p, K⟩
  invFun
    | ⟨0, a, b⟩ => ⟨a, .inl b⟩
    | ⟨n+1, a, p, K⟩ => ⟨a, .inr ⟨n, p, K⟩⟩
  left_inv := by rintro ⟨a, b | ⟨n, p, K⟩⟩ <;> rfl
  right_inv := by rintro ⟨(_ | n), b⟩ <;> rcases b with ⟨a,b⟩ <;> rfl

private theorem earlierJoinOrder_coord_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights × DressedSourceParameter s.val b)
    (g : ℂ) (j : ℕ) (hz : ‖nativeStepRatio (packet7C3SelectedChart P i) g j‖ ≤ 1/2)
    {L : ℝ} (hL : 0 < L) {H I : Type}
    (row : H → NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
    [∀ a, IsFiniteMeasure (row a).measure.variation]
    [∀ a, IsFiniteMeasure (ordinary a).measure.variation] (q : Fin 2 → ℤ × ℤ) :
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L j
    let B := basis (irDim c L)
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    let C := nativeReceivingCovariance D g L j
    (∀ v, HasSum (fun a => B.coord v (Q (earlierJoinEval w Fin.elim0 (ordinary a))))
      (B.coord v (Q A))) →
    ∀ (x : Alg (irDim c L)), parityMap _ x = x →
    (∀ v, HasSum (fun a => B.coord v (Q (earlierJoinEval w q (row a)))) (B.coord v (Q x))) →
    ∀ u, u.Nonempty → (∀ X, B.coord u (Q X) = B.coord u X) →
    (∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
      ∏ l, finiteWindowTransferCharacter T z (q l)) →
    let e := earlierJoinOrderEquiv row ordinary
    let F (a : Σ a : H, earlierJoinChildren ordinary (row a)) :=
      B.coord u (earlierJoinEval w q (earlierJoinChild D g L j ordinary (row a.1) a.2))
    Summable (fun a => ‖F a‖) →
    ∀ r, HasSum (fun a : earlierJoinOrderLabel row ordinary r => F (e.symm ⟨r,a⟩))
      (B.coord u (coeff r (markedStepLogSeries (partialWick C) (substitute A)
        (substitute (rescaleEven (nativeDivisor D g j)⁻¹ x))))) := by
  classical
  intro D c T w Q B V A C hOrd x hx hRows u hu hMask hCharge e F hF r
  let hT : 0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L :=
    mul_pos (packet7InitialRadius_half_pos D) hL
  letI : Fact (0 < packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L) := ⟨hT⟩
  letI : Fact (0 < ((2 : ℝ)^j)⁻¹*(packet7InitialRadius (packet7C3SelectedChart P i) / 2 * L)) :=
    ⟨mul_pos (by positivity) hT⟩
  let F' (p : Σ r, earlierJoinOrderLabel row ordinary r) := F (e.symm p)
  have hs : Summable (F' ∘ Sigma.mk r) :=
    ((e.symm.summable_iff.mpr hF.of_norm).sigma_factor r)
  have hValue : (∑' a : earlierJoinOrderLabel row ordinary r, F' ⟨r,a⟩) =
      B.coord u (coeff r (markedStepLogSeries (partialWick C) (substitute A)
        (substitute (rescaleEven (nativeDivisor D g j)⁻¹ x)))) := by
    cases r with
    | zero =>
      have hZero := nativeMarkedOrder_hasSum_of_maskedRows_of_even D g L j 0 x hx
        (fun a => earlierJoinEval w Fin.elim0 (ordinary a)) (fun a => earlierJoinEval w q (row a))
        (fun v => (hOrd v).summable.norm) hOrd (fun v => (hRows v).summable.norm) hRows
        (B.coord u) hMask
      change (∑' a : Σ a : H, Unit ⊕ NativePositionProperUnarySubset (row a).colors,
        (F' ∘ Sigma.mk 0) a) = _
      rw [hs.tsum_sigma, ← hZero.tsum_eq]
      refine Eq.trans ?_ ((Equiv.prodUnique H (Fin 0 → I)).symm.tsum_eq _)
      apply tsum_congr
      intro a
      rw [tsum_fintype, Fintype.sum_sum_type]
      simp only [F', F, e, earlierJoinOrderEquiv, Equiv.coe_fn_symm_mk,
        Function.comp_apply, Finset.univ_unique, Finset.sum_singleton,
        earlierJoinChild, earlierJoinEval]
      rw [← selectedNativeTwoSourceUnaryTransfer_coord_eq_carry_add_proper P i g j hz hL
        (row a).even (row a).positive (row a).colors (row a).dirs (row a).dirs_length
        (row a).measure q u hu hCharge]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul]
      let p := (Equiv.prodUnique H (Fin 0 → I)).symm a
      let Z := rescaleEven (nativeDivisor D g j)⁻¹ (earlierJoinEval w q (row a))
      have hArgs : (fun _ : Fin 1 => splitAlg (substitute Z)) =
          (fun k => splitAlg (substitute
            (Fin.cons (α := fun _ => Alg (irDim c L)) Z
              ((fun t => earlierJoinEval w Fin.elim0 (ordinary t)) ∘ p.2) k))) := by
        funext k
        rw [Fin.eq_zero k, Fin.cons_zero]
      change B.coord u (phiEmbed (gaussianCovarianceJointCumulant (Matrix.diagonal C)
          (fun _ : Fin 1 => splitAlg (substitute Z)))) = _
      rw [hArgs]
      rfl
    | succ r =>
      have h := selectedNativeTwoSourceTransferOrder_hasSum_retainedSubsets P i g j (r+1) hz hL
        (fun a => (ordinary a).even) (fun a => (row a).even)
        (fun a => (ordinary a).colors) (fun a => (row a).colors)
        (fun a => (ordinary a).dirs) (fun a => (row a).dirs)
        (fun a => (ordinary a).dirs_length) (fun a => (row a).dirs_length)
        (fun a => (ordinary a).measure) (fun a => (row a).measure) q hOrd x hx hRows u hu hMask hCharge
      change (∑' a : Σ a : H, Σ p : Fin (r+1) → I, NativePositionRetainedSubset
        (fun k => (earlierJoinWords (row a) ordinary p k).degree)
        (fun k => (earlierJoinWords (row a) ordinary p k).colors), (F' ∘ Sigma.mk (r+1)) a) = _
      rw [hs.tsum_sigma, ← h.tsum_eq]
      rw [h.summable.tsum_prod]
      apply tsum_congr
      intro a
      rw [(hs.sigma_factor a).tsum_sigma]
      apply tsum_congr
      intro p
      rw [tsum_fintype]
      apply Finset.sum_congr rfl
      intro K _
      -- Every ordered tuple uses the same divided root and unchanged ordinary words.
      simp only [F', F, e, earlierJoinOrderEquiv, Equiv.coe_fn_symm_mk, earlierJoinChild, earlierJoinEval,
        earlierJoinConnectedWord]
      refine congrArg (fun μ => B.coord u (finiteWindowTransferWord w K.colors
        (K.directions (fun k => (earlierJoinWords (row a) ordinary p k).dirs)) q
        (K.coefficient (nativePositionShellGeometryT D g j L) 0
          (fun k => (earlierJoinWords (row a) ordinary p k).dirs) (twoSourceTransferRootSlots (r+1))
          μ (fun _ => 1) 1))) ?_
      funext k
      refine Fin.cases ?_ (fun k => ?_) k
      · rfl
      · rw [if_neg (Fin.succ_ne_zero k), one_pow]
        change (ordinary (p k)).measure = (1 : ℂ) • (ordinary (p k)).measure
        rw [one_smul]
  rw [← hValue]
  exact hs.hasSum

/-- On the selected complex disc, the signed sum over one literal
generation of the neutral joint track is the masked native successor. -/
theorem selectedEarlierJoinChildren_masked_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (j : ℕ) (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    let C := nativeReceivingCovariance D g L j
    1 ≤ T → ‖nativeStepRatio D g j‖ ≤ 1/2 →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
    Summable (fun n => ‖scalarPart (stepLogCoefficient C (substitute A) n)‖) →
    ∀ {H I : Type} (row : H → NativeEarlierJoinWord 2) (ordinary : I → NativeEarlierJoinWord 0)
      (q : Fin 2 → ℤ × ℤ) (x : Alg (irDim c L)) (κ ρ : ℝ), 0 ≤ κ → 0 < ρ →
    (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
    nativeEarlierJoinFamilyMass row T κ ρ (R j) < ⊤ →
    nativeEarlierJoinFamilyMass ordinary T κ ρ (R j) < ⊤ →
    (let next (a : Σ a : H, earlierJoinChildren ordinary (row a)) :=
      earlierJoinChild D g L j ordinary (row a.1) a.2
     nativeEarlierJoinFamilyMass next T κ ρ (R (j+1)) < ⊤) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinary a))))
      ((basis _).coord u (Q j A))) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w q (row a))))
      ((basis _).coord u (Q j x))) →
    ∀ u, HasSum (fun a : Σ a : H, earlierJoinChildren ordinary (row a) =>
      (basis _).coord u (Q (j+1) (earlierJoinEval w q (earlierJoinChild D g L j ordinary (row a.1) a.2))))
      ((basis _).coord u (Q (j+1) (nativeReceivingTransfer D g L j x))) := by
  obtain ⟨δ, hδ, hNonneutral⟩ := selectedReceivingTransfer_coord_eq_zero_of_nonneutral P
  refine ⟨δ, hδ, ?_⟩
  intro i g hg j L hL D c T w Q R V A C hSide hz hUV hIR hVac H I row ordinary q x κ ρ hκ hρ hq
    hx hChar hIn hOrdMass hNext hOrd hRows u
  letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let next (a : Σ a : H, earlierJoinChildren ordinary (row a)) :=
    earlierJoinChild D g L j ordinary (row a.1) a.2
  let F a := earlierJoinEval w q (next a)
  let y := nativeReceivingTransfer D g L j x
  have hR (k : ℕ) : 0 < R k := inv_pos.mpr (pow_pos zero_lt_two k)
  letI : Fact (0 < R j * T) := ⟨mul_pos (hR j) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
  letI : Fact (0 < R (j+1) * T) := ⟨mul_pos (hR (j+1)) (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
  let rowFinite (a : H) : IsFiniteMeasure (row a).measure.variation :=
    earlierJoin_finite_variation w row κ ρ (R j) hκ hρ (hR j) hIn a
  let ordFinite (a : I) : IsFiniteMeasure (ordinary a).measure.variation :=
    earlierJoin_finite_variation w ordinary κ ρ (R j) hκ hρ (hR j) hOrdMass a
  change nativeEarlierJoinFamilyMass next T κ ρ (R (j+1)) < ⊤ at hNext
  let nextFinite (a : Σ a : H, earlierJoinChildren ordinary (row a)) :
      IsFiniteMeasure (next a).measure.variation :=
    earlierJoin_finite_variation w next κ ρ (R (j+1)) hκ hρ (hR (j+1)) hNext a
  change HasSum (fun a => (basis _).coord u (Q (j+1) (F a))) ((basis _).coord u (Q (j+1) y))
  obtain ⟨d, hd, hQ⟩ := coord_receivingProjection c L (j+1) u
  rcases hd with rfl | rfl
  · simpa only [Q, hQ, zero_mul] using (hasSum_zero : HasSum (fun _ : Σ a : H,
        earlierJoinChildren ordinary (row a) => (0 : ℂ)) 0)
  have hQ' Z : (basis _).coord u (Q (j+1) Z) = (basis _).coord u Z := by
    simpa only [Q, one_mul] using hQ Z
  have hQin Z : (basis _).coord u (Q j Z) = (basis _).coord u Z := by
    rw [← hQ', nativeReceivingLowModeProjection_succ_apply c L (show 0 < c by have := packet7InitialRadius_half_pos D; dsimp [c]; linarith), hQ']
  simp only [hQ']
  by_cases hu : u.Nonempty
  · by_cases hPhi : ∀ l ∈ u, InPhiBlock l
    · by_cases hConserve : ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) =
          ∏ l, finiteWindowTransferCharacter T z (q l)
      · let e := earlierJoinOrderEquiv row ordinary
        have hFin := earlierJoin_summable_coord w next q κ ρ (R (j+1)) hκ hρ (hR (j+1)) hNext u hu
        have hOrders := earlierJoinOrder_coord_hasSum P i g j hz hL row ordinary q
          hOrd x hx hRows u hu hQin hConserve hFin
        have hNative := nativeTransfer_coord_hasSum_of_vacuumLog D g L j x hUV hIR hVac u hu
        have hall := e.symm.summable_iff.mpr hFin.of_norm
        have hEq := (hall.hasSum.sigma hOrders).unique hNative
        have hSum := e.symm.hasSum_iff.mp hall.hasSum
        rw [hEq] at hSum
        exact hSum
      · have hn : ¬ ∀ z, (∏ l ∈ u, nativeCenteredRetainedTranslation c L T z l) = 1 := by
          simpa only [hq] using hConserve
        rw [show (basis _).coord u y = 0 from
          hNonneutral i g hg L hL hSide j T x hChar u hPhi hn]
        exact hasSum_zero.congr_fun fun a =>
          finiteWindowTransferWord_coord_eq_zero_of_nonconserving w (next a).even (next a).colors
            (next a).dirs q (next a).measure u (not_forall.mp hConserve)
    · rw [show (basis _).coord u y = 0 from
        coord_nativeReceivingTransfer_eq_zero_of_not_all_phi D g L j x u hPhi]
      exact hasSum_zero.congr_fun fun a =>
        finiteWindowTransferWord_coord_eq_zero_of_not_all_phi w (next a).colors (next a).dirs q
          (next a).measure u hPhi
  · have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hu
    subst u
    rw [show (basis _).coord ∅ y = 0 from scalarPart_nativeReceivingTransfer D g L j x]
    refine hasSum_zero.congr_fun fun a => ?_
    exact finiteWindowTransferWord_coord_eq_zero_of_card_ne w (next a).colors (next a).dirs
      q (next a).measure ∅ (by simpa only [Finset.card_empty] using (next a).positive.ne)

/-- The iterated signed track reads the native evolution on the
receiving mask of every lag up to the specified stop. -/
theorem selectedEarlierJoinTrack_masked_hasSum
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ δ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ), ‖g‖ < δ →
    ∀ (L : ℝ) (hL : 0 < L),
    let D := packet7C3SelectedChart P i
    let c := packet7InitialRadius D
    let T := c/2*L
    letI : Fact (0 < T) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
    let w : Window := ⟨D, L, hL, 0⟩
    let Q := nativeReceivingLowModeProjection c L
    let R (j : ℕ) := ((2 : ℝ)^j)⁻¹
    let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
    let A j := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
    1 ≤ T →
    (∀ᶠ N : ℤ in atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
      packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
    ∀ {H : Type} (birth : H → NativeEarlierJoinWord 2) (start lag : ℕ)
      {I : ℕ → Type} (ordinary : ∀ j, I j → NativeEarlierJoinWord 0)
      (q : Fin 2 → ℤ × ℤ) (x : Alg (irDim c L)) (κ ρ : ℝ), 0 ≤ κ → 0 < ρ →
    (∀ z, ∏ l, finiteWindowTransferCharacter T z (q l) = 1) →
    parityMap _ x = x → (∀ z, nativeOrdinaryTranslate c L T z x = x) →
    (∀ k < start+lag, nativeReceivingVacuum D g L k ≠ 0) →
    (∀ n < lag, let j := start+n
      ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
      Summable (fun r => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
        (substitute (A j)) r)‖) ∧
      nativeEarlierJoinFamilyMass (ordinary j) T κ ρ (R j) < ⊤ ∧
      ∀ u, HasSum (fun a => (basis _).coord u (Q j (earlierJoinEval w Fin.elim0 (ordinary j a))))
        ((basis _).coord u (Q j (A j)))) →
    (∀ n ≤ lag, nativeEarlierJoinFamilyMass (nativeEarlierJoinTrack birth D g L start ordinary n).2
      T κ ρ (R (start+n)) < ⊤) →
    (∀ u, HasSum (fun a => (basis _).coord u (Q start (earlierJoinEval w q (birth a))))
      ((basis _).coord u (Q start x))) →
    let track := nativeEarlierJoinTrack birth D g L start ordinary lag
    let J := sourceRemainderEvolution (nativeReceivingTransfer D g L) start (start+lag) x
    ∀ u, HasSum (fun a => (basis _).coord u (Q (start+lag) (earlierJoinEval w q (track.2 a))))
      ((basis _).coord u (Q (start+lag) J)) := by
  obtain ⟨δ, hδ, hStep⟩ := selectedEarlierJoinChildren_masked_hasSum P
  obtain ⟨δ', hδ', hTranslate⟩ := selectedReceivingTransfer_translate P
  refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
  intro i g hg L hL D c T w Q R V A hSide hUV H birth start lag I ordinary q x κ ρ hκ hρ hq
    hx hChar hIR hOrd hMass hBirth track J
  letI : Fact (0 < packet7InitialRadius D / 2 * L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hL⟩
  let X n := sourceRemainderEvolution (nativeReceivingTransfer D g L) start (start+n) x
  let rows n := nativeEarlierJoinTrack birth D g L start ordinary n
  have hX (n : ℕ) : X (n+1) = nativeReceivingTransfer D g L (start+n) (X n) := by
    dsimp only [X]
    rw [show start+(n+1) = (start+n)+1 by omega]
    simp only [sourceRemainderEvolution, ite_eq_left (Nat.le_add_right start n), LinearMap.comp_apply]
  have hXzero : X 0 = x := by simp only [X, Nat.add_zero, sourceRemainderEvolution_self, LinearMap.id_apply]
  have hRead (n : ℕ) (hn : n ≤ lag) :
      parityMap _ (X n) = X n ∧ (∀ z, nativeOrdinaryTranslate c L T z (X n) = X n) ∧
      ∀ u, HasSum (fun a => (basis _).coord u (Q (start+n) (earlierJoinEval w q ((rows n).2 a))))
        ((basis _).coord u (Q (start+n) (X n))) := by
    induction n with
    | zero => simpa only [hXzero, rows, nativeEarlierJoinTrack, Nat.add_zero] using
        And.intro hx (And.intro hChar hBirth)
    | succ n ih =>
      have hn' : n < lag := by omega
      obtain ⟨hEven, hNeutral, hPrev⟩ := ih hn'.le
      obtain ⟨hz, hVac, hOrdMass, hOrdRead⟩ := hOrd n hn'
      have hVacPrefix k (hk : k < start+n) := hIR k (by omega)
      have hNext := hStep i g (lt_of_lt_of_le hg (min_le_left ..)) (start+n) L hL hSide hz hUV
        hVacPrefix hVac (rows n).2 (ordinary (start+n)) q (X n) κ ρ hκ hρ hq hEven hNeutral
        (hMass n hn'.le) hOrdMass (hMass (n+1) hn) hOrdRead hPrev
      simp only [hX]
      refine ⟨parityMap_nativeReceivingTransfer D g L (start+n) hEven, fun z => ?_, ?_⟩
      · rw [hTranslate i g (lt_of_lt_of_le hg (min_le_right ..)) L hL hSide (start+n) T z (X n), hNeutral z]
      · simpa only [rows, nativeEarlierJoinTrack, Nat.add_assoc] using hNext
  exact (hRead lag le_rfl).2.2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
