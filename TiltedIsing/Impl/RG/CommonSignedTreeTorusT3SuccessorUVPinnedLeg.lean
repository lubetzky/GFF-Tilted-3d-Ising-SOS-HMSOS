-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLiftMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVReceivingColumn
import Mathlib.Tactic

/-! # The pinned receiving leg of a native history

The pinned slot of a native history receives at the origin, while its emitting site is free. The
sum over the emitting site `i` of one colour of the sum over the derivative label `α` of the modulus
of the receiving coefficient at `(α, 0)` is bounded by the column mass of the signed outgoing
weights, `(√V / N) ‖F‖₁` for a white slot and `(V / √V) ‖F‖₁` for a black slot, times the column sum
of the section resolvent over the emitters of the matching parity
(`uvNativeSection_receive_colSum_le`). The volume factors are those of the row mass
(`uvLiftMass_white`, `uvLiftMass_black`), so they cancel over the colour balanced emitting word. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Q[" T "]" => HexCoord ⧸ Γ[T]
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "Z[" T "]" => (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T

/-- The modulus of one outgoing entry of a white emitting slot. -/
theorem uvLiftEntry_white_norm {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card X[T])) (j : Fin (2 * d)) :
    ‖(physicalTorusUVSiteLift cut y r out (whiteVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      if (out j).2 = true then
        Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
          ‖torusFirstStepActualExternalQuotientValue (T := T) cut y 0
            (torusFirstStepModeQuotientEquiv T (out j).1 -
              torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i))‖ else 0 := by
  have hd : 0 < Real.sqrt cut.cutoff.d.val := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hrB : r / Real.sqrt cut.cutoff.d.val ≠ 0 := div_ne_zero hr hd.ne'
  rw [uvSiteLift_white]
  by_cases h : (out j).2 = true
  · have hv : (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out (i, 0)).2 j =
        -((r / Real.sqrt cut.cutoff.d.val : ℝ) : ℂ) *
          torusFirstStepActualExternalQuotientValue (T := T) cut y 0
            (torusFirstStepModeQuotientEquiv T (out j).1 -
              torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i)) := by
      simp [torusFirstTreesPhysicalSiteVector, h]
    have hu := uvOutgoingUnit_norm_true T y (rB := r / Real.sqrt cut.cutoff.d.val)
      (rW := r * Real.sqrt cut.cutoff.d.val) hrB
    rw [hv, h]
    simp only [↓reduceIte, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    rw [hu]
    have : |r / Real.sqrt cut.cutoff.d.val| ≠ 0 := abs_ne_zero.mpr hrB
    field_simp
  · simp [torusFirstTreesPhysicalSiteVector, h]

/-- The modulus of one outgoing entry of a black emitting slot. -/
theorem uvLiftEntry_black_norm {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card X[T])) (j : Fin (2 * d)) :
    ‖(physicalTorusUVSiteLift cut y r out (blackVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      if (out j).2 = false then
        (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
          ‖torusFirstStepActualExternalQuotientValue (T := T) cut y 0
            (torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) -
              torusFirstStepModeQuotientEquiv T (out j).1)‖ else 0 := by
  have hd : 0 < Real.sqrt cut.cutoff.d.val := Real.sqrt_pos.mpr cut.cutoff.d.property
  have hrW : r * Real.sqrt cut.cutoff.d.val ≠ 0 := mul_ne_zero hr hd.ne'
  have hV : (0 : ℝ) < Fintype.card Q[T] := by
    have : Fintype.card Q[T] = Fintype.card X[T] :=
      Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
    rw [this]; exact_mod_cast Fintype.card_pos
  rw [uvSiteLift_black]
  by_cases h : (out j).2 = false
  · have hv : (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out (i, 1)).2 j =
        ((r * Real.sqrt cut.cutoff.d.val : ℝ) : ℂ) *
          torusFirstStepActualExternalQuotientValue (T := T) cut y 0
            (torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i) -
              torusFirstStepModeQuotientEquiv T (out j).1) := by
      simp [torusFirstTreesPhysicalSiteVector, h]
    have hu := uvOutgoingUnit_norm_false T y (rB := r / Real.sqrt cut.cutoff.d.val)
      (rW := r * Real.sqrt cut.cutoff.d.val) hrW hV
    rw [hv, h]
    simp only [↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hu]
    have : |r * Real.sqrt cut.cutoff.d.val| ≠ 0 := abs_ne_zero.mpr hrW
    have hs : 0 < Real.sqrt (Fintype.card Q[T] : ℝ) := Real.sqrt_pos.mpr hV
    simp only [abs_mul] at hu this ⊢
    field_simp
  · simp [torusFirstTreesPhysicalSiteVector, h]

/-- The column mass of the signed outgoing weights of the white emitting slots at one outgoing
site: the sum over the emitting site. -/
theorem uvLiftColumnMass_white {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin (2 * d)) :
    ∑ i : Fin (Fintype.card X[T]), ‖(physicalTorusUVSiteLift cut y r out (whiteVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      if (out j).2 = true then
        Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) * uvExternalL1 T cut y
      else 0 := by
  simp only [uvLiftEntry_white_norm cut y hr out _ j]
  by_cases h : (out j).2 = true
  · simp only [h, ↓reduceIte]
    rw [← Finset.mul_sum]
    congr 1
    unfold uvExternalL1
    exact Fintype.sum_equiv ((rgBerezinCoordinateIndex T).trans
      ((torusFirstStepModeQuotientEquiv T).toEquiv.trans
        (Equiv.subLeft (torusFirstStepModeQuotientEquiv T (out j).1)))) _ _ (fun _ => rfl)
  · simp [h]

/-- The column mass of the black emitting slots at one outgoing site. -/
theorem uvLiftColumnMass_black {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin (2 * d)) :
    ∑ i : Fin (Fintype.card X[T]), ‖(physicalTorusUVSiteLift cut y r out (blackVector i)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2‖ =
      if (out j).2 = false then
        (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) * uvExternalL1 T cut y
      else 0 := by
  simp only [uvLiftEntry_black_norm cut y hr out _ j]
  by_cases h : (out j).2 = false
  · simp only [h, ↓reduceIte]
    rw [← Finset.mul_sum]
    congr 1
    unfold uvExternalL1
    exact Fintype.sum_equiv ((rgBerezinCoordinateIndex T).trans
      ((torusFirstStepModeQuotientEquiv T).toEquiv.trans
        (Equiv.subRight (torusFirstStepModeQuotientEquiv T (out j).1)))) _ _ (fun _ => rfl)
  · simp [h]

/-- The modulus of an outer receiving coefficient is at most the weights of the outgoing sites
times the moduli of the section resolvent entries at the two jet slots of that site. -/
theorem uvOuterReceive_norm_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (C J : Matrix (Fin m) (Fin m) ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (v : GeneratorSpace d)
    (l : JetLeg × Z[T]) :
    ‖uvFieldNativeSection_outerReceive G ix C J rB rW out v l‖ ≤
      ∑ j, ‖v j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ *
        ∑ w : Fin 2, ‖uvFieldNativeSection_receive ix C J
          ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
            torusFirstStepModeQuotientEquiv T (out j).1) l‖ := by
  unfold uvFieldNativeSection_outerReceive
  dsimp only
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)

/-- The sum over a family of emitting slots of one colour of the moduli of their outer receiving
coefficients at a fixed receiving slot: the column mass `K` of the outgoing weights times the sum of
the moduli of the section resolvent over the emitters of the matching parity. -/
theorem uvOuterReceive_pinnedSum_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    {m d : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (C J : Matrix (Fin m) (Fin m) ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (hout : Function.Injective out) {ι : Type*} [Fintype ι] (v : ι → GeneratorSpace d)
    (b : Bool) {K : ℝ}
    (hK : ∀ j, ∑ i, ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ ≤
      if (out j).2 = b then K else 0) (hK0 : 0 ≤ K)
    (Pr : JetLeg × Z[T] → Prop)
    (hPr : ∀ j, (out j).2 = b → ∀ w : Fin 2,
      Pr ((if (out j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
        torusFirstStepModeQuotientEquiv T (out j).1))
    (l : JetLeg × Z[T]) :
    ∑ i, ‖uvFieldNativeSection_outerReceive G ix C J rB rW out (v i) l‖ ≤
      K * ∑ u : JetLeg × Z[T], if Pr u then ‖uvFieldNativeSection_receive ix C J u l‖ else 0 := by
  classical
  let u (jw : Fin (2 * d) × Fin 2) : JetLeg × Z[T] :=
    ((if (out jw.1).2 then jetWhiteLabel jw.2 else jetBlackLabel jw.2, JetMultiIndex.zero),
      torusFirstStepModeQuotientEquiv T (out jw.1).1)
  let rec' (x : JetLeg × Z[T]) : ℝ := ‖uvFieldNativeSection_receive ix C J x l‖
  let S (j : Fin (2 * d)) : ℝ := ∑ w : Fin 2, rec' (u (j, w))
  have hS : ∀ j, 0 ≤ S j := fun j => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have step1 : ∑ i, ‖uvFieldNativeSection_outerReceive G ix C J rB rW out (v i) l‖ ≤
      ∑ i, ∑ j, ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ * S j :=
    Finset.sum_le_sum fun i _ => uvOuterReceive_norm_le G ix C J rB rW out (v i) l
  have step2 : ∑ i, ∑ j, ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖ * S j =
      ∑ j, (∑ i, ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * S j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
  have step3 : ∑ j, (∑ i, ‖v i j * physicalT3OuterOutgoingSiteUnit T G.twist rB rW (out j).2‖) * S j ≤
      ∑ j, (if (out j).2 = b then K else 0) * S j :=
    Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hK j) (hS j)
  have step4 : ∑ j, (if (out j).2 = b then K else 0) * S j =
      K * ∑ jw ∈ (Finset.univ : Finset (Fin (2 * d) × Fin 2)).filter (fun jw => (out jw.1).2 = b),
        rec' (u jw) := by
    rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : (out j).2 = b
    · simp only [h, ↓reduceIte, S]
    · simp [h]
  have step5 : ∑ jw ∈ (Finset.univ : Finset (Fin (2 * d) × Fin 2)).filter (fun jw => (out jw.1).2 = b),
      rec' (u jw) ≤ ∑ x : JetLeg × Z[T], if Pr x then rec' x else 0 := by
    set s := (Finset.univ : Finset (Fin (2 * d) × Fin 2)).filter (fun jw => (out jw.1).2 = b) with hs
    have hinj : ∀ x ∈ s, ∀ y ∈ s, u x = u y → x = y := by
      rintro ⟨j, w⟩ hx ⟨j', w'⟩ hy hxy
      simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      simp only [u, Prod.mk.injEq] at hxy
      obtain ⟨⟨hlab, -⟩, hq⟩ := hxy
      have hq' : (out j).1 = (out j').1 := (torusFirstStepModeQuotientEquiv T).injective hq
      have hjj : out j = out j' := Prod.ext hq' (hx.trans hy.symm)
      have hj : j = j' := hout hjj
      subst hj
      have hw : w = w' := by
        by_cases hc : (out j).2 = true
        · rw [if_pos hc, if_pos hc] at hlab
          have := congrArg Fin.val hlab
          simp only [jetWhiteLabel] at this
          exact Fin.ext (by omega)
        · rw [if_neg hc, if_neg hc] at hlab
          have := congrArg Fin.val hlab
          simp only [jetBlackLabel] at this
          exact Fin.ext (by omega)
      rw [hw]
    calc ∑ jw ∈ s, rec' (u jw) = ∑ x ∈ s.image u, rec' x := (Finset.sum_image hinj).symm
      _ ≤ ∑ x ∈ Finset.univ.filter Pr, rec' x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
          intro x hx
          obtain ⟨⟨j, w⟩, hjw, rfl⟩ := Finset.mem_image.mp hx
          simp only [hs, Finset.mem_filter, Finset.mem_univ, true_and] at hjw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPr j hjw w⟩
      _ = _ := by rw [Finset.sum_filter]
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ _ := step3
    _ = _ := step4
    _ ≤ _ := mul_le_mul_of_nonneg_left step5 hK0

/-- The pinned receiving leg of an emitting slot: the sum over the derivative label of the modulus
of its receiving coefficient at the origin. -/
@[expose] noncomputable def uvPinnedLeg {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (p : Fin (Fintype.card X[T]) × Fin 2) : ℝ :=
  ∑ α : JetLeg, ‖uvNativeFieldHistoryReceiving G S O ix cut r p (α, 0)‖

theorem uvPinnedLeg_nonneg {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {m : ℕ}
    (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) (r : ℝ)
    (p : Fin (Fintype.card X[T]) × Fin 2) : 0 ≤ uvPinnedLeg G S O ix cut r p :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem uvExternalL1_nonneg (T : RGTorusShape) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) :
    0 ≤ uvExternalL1 T cut y :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The sum over the white emitting sites of the pinned receiving leg: the white column mass
`(√V / N) ‖F‖₁` times `#JetLeg` times the column sum of the white resolvent. -/
theorem uvPinnedLeg_sum_white_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0) :
    ∑ i : Fin (Fintype.card X[T]), uvPinnedLeg G S O ix cut r (i, 0) ≤
      Fintype.card JetLeg * (Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
        uvExternalL1 T cut G.twist *
        (1 + (κ₀ + κ₁) * (2 * (Fintype.card JetMultiIndex * (c₁ / s))) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹)) := by
  unfold uvPinnedLeg
  rw [Finset.sum_comm]
  have hN : (0 : ℝ) < Fintype.card X[T] := by exact_mod_cast Fintype.card_pos
  have hK0 : 0 ≤ Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
      uvExternalL1 T cut G.twist :=
    mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hN.le) (uvExternalL1_nonneg _ _ _)
  calc _ ≤ ∑ α : JetLeg, Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
        uvExternalL1 T cut G.twist *
        (1 + (κ₀ + κ₁) * (2 * (Fintype.card JetMultiIndex * (c₁ / s))) *
          (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) := by
        refine Finset.sum_le_sum fun α _ => ?_
        simp only [uvNativeFieldHistoryReceiving_eq_outerReceive]
        refine (uvOuterReceive_pinnedSum_le G ix _ _ _ _ G.sites G.sites.injective
          (fun i : Fin (Fintype.card X[T]) => physicalTorusUVSiteLift cut G.twist r G.sites
            (physicalTorusOuterWordVector (i, 0))) true
          (K := Real.sqrt (Fintype.card Q[T] : ℝ) / (Fintype.card X[T] : ℝ) *
            uvExternalL1 T cut G.twist)
          (fun j => ?_) hK0 (fun u => ¬ (u.1.1.val % 2 = 0)) (fun j hj w => ?_) (α, 0)).trans ?_
        · have := uvLiftColumnMass_white cut G.twist hr G.sites j
          simpa [physicalTorusOuterWordVector] using this.le
        · rw [if_pos hj]
          simp only [jetWhiteLabel]
          omega
        · refine mul_le_mul_of_nonneg_left ?_ hK0
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
            (uvNativeSection_receive_colSum_le G S O hR hC H hs1 _ hk0 hk1 hq ix (α, 0)).2
          by_cases h : u.1.1.val % 2 = 0 <;> simp [h]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The sum over the black emitting sites of the pinned receiving leg. -/
theorem uvPinnedLeg_sum_black_le
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData) {R : ℝ}
    (hR : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O R)
    {κ' s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ' s' Cint Cgram)
    {κ s c₁ cΓ : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0))
      κ s c₁ cΓ) (hs1 : s ≤ 1) {κ₀ κ₁ : ℝ}
    (hk0 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w none‖ ≤ κ₀)
    (hk1 : ∀ w, ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 0)‖ +
      ‖lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) w (some 1)‖ ≤ κ₁)
    (hq : 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁) < 1)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Z[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0) :
    ∑ i : Fin (Fintype.card X[T]), uvPinnedLeg G S O ix cut r (i, 1) ≤
      Fintype.card JetLeg * ((Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
        uvExternalL1 T cut G.twist *
        (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹) := by
  unfold uvPinnedLeg
  rw [Finset.sum_comm]
  have hV : (0 : ℝ) < Fintype.card Q[T] := by
    have : Fintype.card Q[T] = Fintype.card X[T] :=
      Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
    rw [this]; exact_mod_cast Fintype.card_pos
  have hK0 : 0 ≤ (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
      uvExternalL1 T cut G.twist :=
    mul_nonneg (div_nonneg hV.le (Real.sqrt_nonneg _)) (uvExternalL1_nonneg _ _ _)
  calc _ ≤ ∑ α : JetLeg, (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
        uvExternalL1 T cut G.twist *
        (1 - 2 * (Fintype.card JetMultiIndex * (c₁ / s)) * (κ₀ + s * κ₁))⁻¹ := by
        refine Finset.sum_le_sum fun α _ => ?_
        simp only [uvNativeFieldHistoryReceiving_eq_outerReceive]
        refine (uvOuterReceive_pinnedSum_le G ix _ _ _ _ G.sites G.sites.injective
          (fun i : Fin (Fintype.card X[T]) => physicalTorusUVSiteLift cut G.twist r G.sites
            (physicalTorusOuterWordVector (i, 1))) false
          (K := (Fintype.card Q[T] : ℝ) / Real.sqrt (Fintype.card Q[T] : ℝ) *
            uvExternalL1 T cut G.twist)
          (fun j => ?_) hK0 (fun u => u.1.1.val % 2 = 0) (fun j hj w => ?_) (α, 0)).trans ?_
        · have := uvLiftColumnMass_black cut G.twist hr G.sites j
          simpa [physicalTorusOuterWordVector] using this.le
        · rw [if_neg (by simp [hj])]
          simp only [jetBlackLabel]
          omega
        · refine mul_le_mul_of_nonneg_left ?_ hK0
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun u _ => ?_))
            (uvNativeSection_receive_colSum_le G S O hR hC H hs1 _ hk0 hk1 hq ix (α, 0)).1
          by_cases h : u.1.1.val % 2 = 0 <;> simp [h]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
