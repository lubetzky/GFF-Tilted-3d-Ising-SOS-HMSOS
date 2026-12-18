-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePrice
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedReceiverMark
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVLiftMass
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionTorusWhite
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionGenericWhite
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionCovarianceRows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionBlackReceiveLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionReceiveInverse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialFieldResolvent
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSectionSiteLimit
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedPhysicalSection

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped Matrix Topology

attribute [local instance] Classical.propDecidable

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
  TiltedIsing.Impl.RG.Weak51 PhysicalT3Successor

local notation "Window" => ℕ × Finset HexVertex
local notation "𝓕" =>
  (SProd.sprod (Filter.atTop : Filter ℕ) (Filter.atTop : Filter (Finset HexVertex)))
local notation "Q[" T "]" => Pt ⧸ torusFirstStepModePeriodLattice T
local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- The finite convolution of the twisted exterior and absorbing profiles is
the periodization of their plane convolution. At a short pinned displacement,
its difference from the plane value is bounded by the tail of the entire
convolution. -/
theorem uvSection_shortReceiverConvolution_rootImage_le
    (T : RGTorusShape) {a s A B : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s)
    (τ : AddChar Pt ℂ) (hτ : ∀ x, ‖τ x‖ = 1) (f g : Pt → ℂ)
    (hf : Summable fun x => jetKernelOneStepLineWeight a (s / 2) x * ‖f x‖)
    (hg : Summable fun x => jetKernelOneStepLineWeight a (s / 2) x * ‖g x‖)
    (hA : (∑' x, jetKernelOneStepLineWeight a (s / 2) x * ‖f x‖) ≤ A)
    (hB : (∑' x, jetKernelOneStepLineWeight a (s / 2) x * ‖g x‖) ≤ B)
    (q : Pt) (hq : momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole T / 4) :
    let Γ := torusFirstStepModePeriodLattice T
    let x : Pt ⧸ Γ := q
    ‖(∑ y : Pt ⧸ Γ, uvKernelCosetSum Γ (uvKernelTwist τ f) (x - y) *
        uvKernelCosetSum Γ (uvKernelTwist τ g) y) - τ q * uvKernelConv f g q‖ ≤
      (A * B) * Real.exp (-a * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2)))) := by
  intro Γ x
  let w := jetKernelOneStepLineWeight a (s / 2)
  have hw (z : Pt) : 1 ≤ w z := one_le_jetKernelOneStepLineWeight ha z
  have hwadd (x y : Pt) : w (x + y) ≤ w x * w y :=
    jetKernelOneStepLineWeight_add_le ha (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 2)) x y
  obtain ⟨hc, hcM⟩ := uvKernelConv_weighted_l1 hw hwadd hf hg
  have hmass : (∑' z, w z * ‖uvKernelConv f g z‖) ≤ A * B :=
    hcM.trans (mul_le_mul hA hB
      (tsum_nonneg fun z => mul_nonneg ((zero_le_one.trans (hw z))) (norm_nonneg _))
      ((tsum_nonneg fun z => mul_nonneg ((zero_le_one.trans (hw z))) (norm_nonneg _)).trans hA))
  have htw {k : Pt → ℂ} (hk : Summable fun z => w z * ‖k z‖) :
      Summable fun z => ‖uvKernelTwist τ k z‖ := by
    apply hk.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    rw [uvKernelTwist, norm_mul, hτ, one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (hw z)
  rw [← uvKernelCosetSum_conv (htw hf) (htw hg), uvKernelConv_twist, uvKernelCosetSum_mk]
  exact uvKernelCosetSum_rootImage_error_le T a s (A * B) ha hs τ (uvKernelConv f g)
    hτ hc hmass q hq

/-- One receiving mark in the chart sum keeps the root at the emitter
sent to slot zero. Each other emitter is summed over its full receiving
fibre. The same formula also covers the mark at the root itself. -/
theorem uvSection_shortReceiverMark_chartSum_le
    {A B : Type*} [Fintype A] [Fintype B] [Zero B] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (i : Fin (n + 1))
    (jetWeight : A → ℝ) (hw : ∀ a, 0 ≤ jetWeight a)
    (physical principal : Fin (n + 1) → A × B → ℂ)
    (major : Fin (n + 1) → A × B → ℝ)
    (hPhysical : ∀ j x, ‖physical j x‖ ≤ major j x)
    (hPrincipal : ∀ j x, ‖principal j x‖ ≤ major j x)
    (defect : A × B → ℝ) (hDefect : ∀ x, ‖physical i x - principal i x‖ ≤ defect x) :
    let w (j : Fin (n + 1)) (x : A × B) :=
      jetWeight x.1 * if j = i then defect x else major j x
    (∑ l : (Fin (n + 1) → A) × (Fin n → B),
      (∏ j, jetWeight (l.1 (σ j))) *
        ‖outerFirstChangedFactor
          (fun j => physical j (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j)))
          (fun j => principal j (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j))) i‖) ≤
      (∑ a : A, w (σ.symm 0) (a, 0)) *
        ∏ j : Fin n, ∑ a : A × B, w (σ.symm j.succ) a := by
  classical
  intro w
  rw [← uvSection_sum_pinnedReceivingProducts σ w]
  apply Finset.sum_le_sum
  intro l _
  let x (j : Fin (n + 1)) : A × B := (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j))
  change (∏ j, jetWeight (x j).1) *
    ‖outerFirstChangedFactor (fun j => physical j (x j)) (fun j => principal j (x j)) i‖ ≤
    ∏ j, w j (x j)
  rw [outerFirstChangedFactor, norm_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · exact fun j _ => mul_nonneg (hw _) (norm_nonneg _)
  · intro j _
    apply mul_le_mul_of_nonneg_left _ (hw _)
    by_cases hj : j = i
    · subst j
      simpa using hDefect (x i)
    · by_cases hlt : j < i
      · simpa [hj, hlt] using hPrincipal j (x j)
      · simpa [hj, hlt] using hPhysical j (x j)

/-- The exact signed spatial lift entering the native receiver, with
the balancing radius cancelled in both colours. -/
theorem uvSection_shortNativeLift_mul_siteUnit
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {r : ℝ} (hr : r ≠ 0) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin (Fintype.card X[T]) × Fin 2) (j : Fin (2 * d)) :
    let m := torusFirstStepModeQuotientEquiv T
    let x := m (out j).1
    let z := m (rgBerezinCoordinateIndex T p.1)
    let E := torusFirstStepActualExternalQuotientValue (T := T) cut y 0
    let f := lastModeFourierNormalization T
    let N : ℂ := Fintype.card X[T]
    let V : ℂ := Fintype.card Q[T]
    (physicalTorusUVSiteLift cut y r out (physicalTorusOuterWordVector p)) j *
        physicalT3OuterOutgoingSiteUnit T y (r / Real.sqrt cut.cutoff.d.val)
          (r * Real.sqrt cut.cutoff.d.val) (out j).2 =
      if p.2 = 0 then
        if (out j).2 then -(f * N⁻¹) * E (x - z) else 0
      else
        if (out j).2 then 0 else -(V * (f⁻¹ * torusFirstStepModeGauge y)) * E (z - x) := by
  intro m x z E f N V
  have hd := (Real.sqrt_pos.mpr cut.cutoff.d.property).ne'
  have hB : ((r / Real.sqrt cut.cutoff.d.val : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero hr hd)
  have hW : ((r * Real.sqrt cut.cutoff.d.val : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero hr hd)
  rcases p with ⟨i, c⟩
  by_cases hc : c = 0
  · subst c
    rw [show physicalTorusOuterWordVector (i, 0) = whiteVector i from rfl, uvSiteLift_white]
    cases hb : (out j).2 <;>
      simp only [torusFirstTreesPhysicalSiteVector, physicalT3OuterOutgoingSiteUnit, hb,
        eq_self, ite_true, Bool.false_eq_true, ite_false, zero_mul, m, x, z, E, f, N]
    field_simp [hB]
  · have h1 : c = 1 := by omega
    subst c
    rw [show physicalTorusOuterWordVector (i, 1) = blackVector i from rfl, uvSiteLift_black]
    cases hb : (out j).2 <;>
      simp only [torusFirstTreesPhysicalSiteVector, physicalT3OuterOutgoingSiteUnit, hb,
        one_ne_zero, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, zero_mul,
        m, x, z, E, f, V]
    field_simp [hW]

/-- The native exterior lift uses the coset sum of the selected exterior
kernel twisted by the inverse orientation character. -/
theorem uvSection_shortActualExternal_eq_cosetSum
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (q : Q[d.T]) :
    torusFirstStepActualExternalQuotientValue (T := d.T) (P.cut d.i) d.G.twist 0 q =
      uvKernelCosetSum (torusFirstStepModePeriodLattice d.T)
        (uvKernelTwist (torusFirstStepOrientationCharacter d.G.twist)⁻¹
          ((P.K d.i).externalKernel d.y)) q := by
  let Γ := torusFirstStepModePeriodLattice d.T
  let τ := torusFirstStepOrientationCharacter d.G.twist
  let f := (P.K d.i).externalKernel d.y
  let x := infraredTorusImageEquiv Γ (q, 0)
  have hx : (x : Q[d.T]) = q := infraredTorusImageEquiv_quotient Γ q 0
  rw [← hx, uvKernelCosetSum_mk]
  have h := uvSectionS8ShortActualExternal_eq_selectedImageSum d x
  have hτ : τ x ≠ 0 := by
    intro he
    have hn := torusFirstStepOrientationCharacter_norm d.G.twist x
    rw [he, norm_zero] at hn
    exact zero_ne_one hn
  apply mul_left_cancel₀ hτ
  rw [h, firstStepTwistedImageSum, ← tsum_mul_left]
  apply tsum_congr
  intro γ
  change (τ⁻¹) γ.val * f (x + γ.val) =
    τ x * ((τ⁻¹) (x + γ.val) * f (x + γ.val))
  rw [AddChar.map_add_eq_mul]
  have hInv : τ x * (τ⁻¹) x = 1 := by
    rw [AddChar.inv_apply, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  rw [← mul_assoc, ← mul_assoc, hInv, one_mul]

/-- The receiving-leg gauge turns the periodized phased plane row into
a twisted coset sum at the displacement from the emitting site. -/
theorem uvSection_shortReceiver_shiftedPeriodization
    (Γ : AddSubgroup Pt) (phase gauge : AddChar Pt ℂ)
    (row : Pt → ℂ) (owner : Pt) (q : Pt ⧸ Γ) :
    let x := infraredTorusImageEquiv Γ (q, 0)
    gauge x *
        infraredTwistedPeriodization Γ (gauge.compAddMonoidHom Γ.subtype)
          (fun z => phase z * row (z - owner)) q =
      (gauge * phase) owner *
        uvKernelCosetSum Γ (uvKernelTwist (gauge * phase) row) (q - (owner : Pt ⧸ Γ)) := by
  intro x
  have hx : (x : Pt ⧸ Γ) = q := infraredTorusImageEquiv_quotient Γ q 0
  have hd : ((x - owner : Pt) : Pt ⧸ Γ) = q - (owner : Pt ⧸ Γ) := by
    rw [QuotientAddGroup.mk_sub, hx]
  rw [← hd, uvKernelCosetSum_mk, infraredTwistedPeriodization, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro γ
  rw [infraredTorusImageEquiv_add]
  change gauge x * (gauge γ.val * (phase (x + γ.val) * row (x + γ.val - owner))) =
    (gauge * phase) owner * ((gauge * phase) (x - owner + γ.val) * row (x - owner + γ.val))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul,
    show x - owner + γ.val = x + γ.val - owner by abel]
  rw [← mul_assoc]
  change (gauge * phase) (x + γ.val) * row (x + γ.val - owner) =
    (gauge * phase) owner * ((gauge * phase) (x + γ.val - owner) * row (x + γ.val - owner))
  rw [← mul_assoc, ← AddChar.map_add_eq_mul,
    show owner + (x + γ.val - owner) = x + γ.val by abel]

/-- The black zero-jet native receiver is the exact quotient convolution
of the outgoing external profile and the black absorbing resolvent. -/
theorem uvSection_shortNativeBlackReceiver_eq_convolution
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Ci Cg)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (i : Fin (Fintype.card X[T])) (g : Fin 2) (q : Q[T]) :
    let Γ := torusFirstStepModePeriodLattice T
    let z := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i)
    let E := torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0
    let R := uvKernelCosetSum Γ (uvKernelTwist (G.flavorTwist O g)
      (uvKernelRes (fun x => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O g x)))
    uvNativeFieldHistoryReceiving G S O ix cut r (i, 1) ((jetBlackLabel g, JetMultiIndex.zero), q) =
      -(↑(Fintype.card Q[T]) * ((lastModeFourierNormalization T)⁻¹ *
        torusFirstStepModeGauge G.twist)) * ∑ y : Q[T], E (z - y) * R (y - q) := by
  classical
  intro Γ z E R
  let C := uvNativeSectionCovariance G O ix
  let J := uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix
  let u : ℂ := -(↑(Fintype.card Q[T]) * ((lastModeFourierNormalization T)⁻¹ *
    torusFirstStepModeGauge G.twist))
  let Qb (j : Q[T] × Bool) : ℂ := if j.2 then 0 else u * E (z - j.1) * R (j.1 - q)
  let e := G.sites.trans ((torusFirstStepModeQuotientEquiv T).toEquiv.prodCongr (Equiv.refl Bool))
  rw [uvNativeFieldHistoryReceiving_eq_outerReceive]
  unfold uvFieldNativeSection_outerReceive
  change _ = u * ∑ y : Q[T], E (z - y) * R (y - q)
  calc
    _ = ∑ j, Qb j := by
      apply Fintype.sum_equiv e
      intro j
      dsimp only
      rw [uvSection_shortNativeLift_mul_siteUnit cut G.twist hr]
      change (if (G.sites j).2 then 0 else u * E (z - (e j).1)) *
        (∑ w : Fin 2, uvFieldNativeSection_receive ix C J
          ((if (G.sites j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero),
          (e j).1) ((jetBlackLabel g, JetMultiIndex.zero), q)) = Qb (e j)
      by_cases hb : (G.sites j).2 = true
      · simp [Qb, e, hb]
      · have hb' : (G.sites j).2 = false := Bool.eq_false_iff.mpr hb
        have hw (w : Fin 2) : (jetBlackLabel w).val % 2 = 0 := by fin_cases w <;> decide
        have hentry := (uvTorus_blackReceive G S O hM H ix).1
        have hsum :
            (∑ w : Fin 2, uvFieldNativeSection_receive ix C J
              ((jetBlackLabel w, JetMultiIndex.zero), (e j).1)
              ((jetBlackLabel g, JetMultiIndex.zero), q)) = R ((e j).1 - q) := by
          simp only [uvFieldNativeSection_receive, hw, ite_true, C, J, hentry, R, Γ]
          simp
        simp only [Qb, show (e j).2 = false from hb', hb', Bool.false_eq_true, ite_false, hsum]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Qb, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, zero_add, mul_assoc]

/-- The white native receiver is the quotient convolution of the exterior
profile with the white absorbing column, keeping its differentiated jet label. -/
theorem uvSection_shortNativeWhiteReceiver_eq_convolution
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Ci Cg)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (i : Fin (Fintype.card X[T])) (g : Fin 2) (a : Option (Fin 2)) (q : Q[T]) :
    let Γ := torusFirstStepModePeriodLattice T
    let z := torusFirstStepModeQuotientEquiv T (rgBerezinCoordinateIndex T i)
    let E := torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0
    let R := uvKernelCosetSum Γ (uvKernelTwist (G.flavorTwist O g)
      (uvKernelConv (uvKernelRes (fun x => -uvSectionReducedKernel (sourceFastSetup S.family S.member) O g x))
        (uvSectionPlaneLine O g JetMultiIndex.zero JetMultiIndex.zero)))
    let c := lastMode_compensatingJetCoefficient (sourceFastSetup S.family S.member) g a
    uvNativeFieldHistoryReceiving G S O ix cut r (i, 0)
        ((jetWhiteLabel g, a.elim JetMultiIndex.zero JetMultiIndex.unit), q) =
      -(lastModeFourierNormalization T * (↑(Fintype.card X[T]) : ℂ)⁻¹) *
        ∑ y : Q[T], E (y - z) * ((if a = none ∧ q = y then 1 else 0) - c * R (q - y)) := by
  classical
  intro Γ z E R c
  let C := uvNativeSectionCovariance G O ix
  let J := uvFieldNativeSectionCompensator (sourceFastSetup S.family S.member) ix
  let u : ℂ := -(lastModeFourierNormalization T * (↑(Fintype.card X[T]) : ℂ)⁻¹)
  let W (y : Q[T]) := (if a = none ∧ q = y then 1 else 0) - c * R (q - y)
  let Qw (j : Q[T] × Bool) : ℂ := if j.2 then u * E (j.1 - z) * W j.1 else 0
  let e := G.sites.trans ((torusFirstStepModeQuotientEquiv T).toEquiv.prodCongr (Equiv.refl Bool))
  rw [uvNativeFieldHistoryReceiving_eq_outerReceive]
  unfold uvFieldNativeSection_outerReceive
  change _ = u * ∑ y : Q[T], E (y - z) * W y
  calc
    _ = ∑ j, Qw j := by
      apply Fintype.sum_equiv e
      intro j
      dsimp only
      rw [uvSection_shortNativeLift_mul_siteUnit cut G.twist hr]
      let y : Q[T] := (e j).1
      change (if (G.sites j).2 then u * E (y - z) else 0) *
        (∑ w : Fin 2, uvFieldNativeSection_receive ix C J
          ((if (G.sites j).2 then jetWhiteLabel w else jetBlackLabel w, JetMultiIndex.zero), y)
          ((jetWhiteLabel g, a.elim JetMultiIndex.zero JetMultiIndex.unit), q)) = Qw (e j)
      by_cases hb : (G.sites j).2 = true
      · have hw (w : Fin 2) : (jetWhiteLabel w).val % 2 ≠ 0 := by fin_cases w <;> decide
        have hjet :
            a.elim JetMultiIndex.zero JetMultiIndex.unit = JetMultiIndex.zero ↔ a = none := by
          cases a with
          | none => simp
          | some k => fin_cases k <;> decide
        have hentry := (uvTorus_whiteReceive G S O hM H ix).1
        have hsum :
            (∑ w : Fin 2, uvFieldNativeSection_receive ix C J
              ((jetWhiteLabel w, JetMultiIndex.zero), y)
              ((jetWhiteLabel g, a.elim JetMultiIndex.zero JetMultiIndex.unit), q)) = W y := by
          simp only [uvFieldNativeSection_receive, hw, ite_false, ← Matrix.transpose_nonsing_inv,
            Matrix.transpose_apply, C, J, hentry, W, R, c, Equiv.apply_eq_iff_eq,
            Prod.mk.injEq, uvWhiteLabel_injective.eq_iff, hjet, Finset.sum_sub_distrib, Γ]
          by_cases h : a = none ∧ q = y <;> simp [h]
          exact fun ha hq => h ⟨ha, hq⟩
        simp only [Qw, show (e j).2 = true from hb, hb, ite_true, hsum, y]
      · have hb' : (G.sites j).2 = false := Bool.eq_false_iff.mpr hb
        simp only [Qw, show (e j).2 = false from hb', hb', Bool.false_eq_true, ite_false, zero_mul]
    _ = _ := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Qw, Fintype.sum_bool, Bool.false_eq_true, ite_false, ite_true, add_zero, mul_assoc]

/-- The exterior character and the flavour character differ by the Fermi
phase. Moving that phase onto the plane exterior profile leaves the
convolution periodized in the flavour character. -/
theorem uvSection_shortExteriorAbsorption_periodize
    (T : RGTorusShape) (τ phase : AddChar Pt ℂ)
    (hτ : ∀ x, ‖τ x‖ = 1) (hphase : ∀ x, ‖phase x‖ = 1)
    (f g : Pt → ℂ) (hf : Summable fun x => ‖f x‖) (hg : Summable fun x => ‖g x‖)
    (q : Q[T]) :
    let Γ := torusFirstStepModePeriodLattice T
    (∑ y : Q[T], uvKernelCosetSum Γ (uvKernelTwist τ f) (q - y) *
      uvKernelCosetSum Γ (uvKernelTwist (phase * τ) g) y) =
        uvKernelCosetSum Γ (uvKernelTwist (phase * τ)
          (uvKernelConv (uvKernelTwist phase⁻¹ f) g)) q := by
  intro Γ
  have hTwist : uvKernelTwist (phase * τ) (uvKernelTwist phase⁻¹ f) = uvKernelTwist τ f := by
    funext x
    have hu : phase x * (phase⁻¹) x = 1 := by
      rw [AddChar.inv_apply, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    change (phase x * τ x) * ((phase⁻¹) x * f x) = τ x * f x
    rw [mul_mul_mul_comm, hu, one_mul]
  have hfs : Summable fun x => ‖uvKernelTwist τ f x‖ := by
    simpa only [uvKernelTwist, norm_mul, hτ, one_mul] using hf
  have hgs : Summable fun x => ‖uvKernelTwist (phase * τ) g x‖ := by
    change Summable fun x => ‖(phase x * τ x) * g x‖
    simpa only [norm_mul, hphase, hτ, one_mul] using hg
  rw [← uvKernelCosetSum_conv hfs hgs, ← hTwist, uvKernelConv_twist]

/-- The physical black receiver, including its exterior lift, uses one
flavour-twisted plane convolution evaluated on the torus. -/
theorem uvSection_shortNativeBlackReceiver_eq_periodized
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (q : Q[d.T]) :
    let O := P.O d.i d.y
    let Γ := torusFirstStepModePeriodLattice d.T
    let z := torusFirstStepModeQuotientEquiv d.T (rgBerezinCoordinateIndex d.T i)
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let K := (P.K d.i).externalKernel d.y
    let R := uvKernelRes (fun x => -uvSectionReducedKernel
      (sourceFastSetup d.frame.family d.frame.member) O g x)
    uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 1) ((jetBlackLabel g, JetMultiIndex.zero), q) =
      -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
        torusFirstStepModeGauge d.G.twist)) *
        uvKernelCosetSum Γ (uvKernelTwist (d.G.flavorTwist O g)
          (uvKernelConv (uvKernelTwist phase⁻¹ K) R)) (z - q) := by
  intro O Γ z phase K R
  let τ := (torusFirstStepOrientationCharacter d.G.twist)⁻¹
  have hτ (x : Pt) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm d.G.twist (-x)
  have hphase (x : Pt) : ‖phase x‖ = 1 := by
    exact Complex.norm_exp_I_mul_ofReal _
  have hK : Summable fun x => ‖K x‖ := by
    apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      positivity [P.C.externalExponent_pos]))
  obtain ⟨hred, hsmall⟩ := uvReducedKernel_neg_l1 hM g
  obtain ⟨hR, _⟩ := uvKernelRes_l1 hred hsmall (by norm_num : (1 / 2 : ℝ) < 1)
  rw [uvSection_shortNativeBlackReceiver_eq_convolution d.G d.frame O hM H d.nativeIx (P.cut d.i)
    hr]
  congr 1
  simp_rw [uvSection_shortActualExternal_eq_cosetSum d]
  have hsum := uvSection_shortExteriorAbsorption_periodize d.T τ phase hτ hphase K R hK hR (z - q)
  refine (Fintype.sum_equiv (Equiv.subRight q) _ _ (fun y => ?_)).trans hsum
  simp only [Equiv.subRight_apply, show z - q - (y - q) = z - y by abel]
  rfl

/-- The physical white receiver has the same periodized exterior profile
and an absorbed correction with the compensating jet coefficient. -/
theorem uvSection_shortNativeWhiteReceiver_eq_periodized
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (a : Option (Fin 2)) (q : Q[d.T]) :
    let O := P.O d.i d.y
    let Γ := torusFirstStepModePeriodLattice d.T
    let z := torusFirstStepModeQuotientEquiv d.T (rgBerezinCoordinateIndex d.T i)
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let K := (P.K d.i).externalKernel d.y
    let E := torusFirstStepActualExternalQuotientValue (T := d.T) (P.cut d.i) d.G.twist 0
    let R := uvKernelRes (fun x => -uvSectionReducedKernel
      (sourceFastSetup d.frame.family d.frame.member) O g x)
    let L := uvSectionPlaneLine O g JetMultiIndex.zero JetMultiIndex.zero
    let c := lastMode_compensatingJetCoefficient (sourceFastSetup d.frame.family d.frame.member) g a
    uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 0) ((jetWhiteLabel g, a.elim JetMultiIndex.zero JetMultiIndex.unit), q) =
      -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹) *
        ((if a = none then E (q - z) else 0) -
          c * uvKernelCosetSum Γ (uvKernelTwist (d.G.flavorTwist O g)
            (uvKernelConv (uvKernelTwist phase⁻¹ K) (uvKernelConv R L))) (q - z)) := by
  intro O Γ z phase K E R L c
  let τ := (torusFirstStepOrientationCharacter d.G.twist)⁻¹
  let C := uvKernelCosetSum Γ (uvKernelTwist (d.G.flavorTwist O g) (uvKernelConv R L))
  have hτ (x : Pt) : ‖τ x‖ = 1 := torusFirstStepOrientationCharacter_norm d.G.twist (-x)
  have hphase (x : Pt) : ‖phase x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hK : Summable fun x => ‖K x‖ := by
    apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      positivity [P.C.externalExponent_pos]))
  obtain ⟨hred, hsmall⟩ := uvReducedKernel_neg_l1 hM g
  obtain ⟨hR, _⟩ := uvKernelRes_l1 hred hsmall (by norm_num : (1 / 2 : ℝ) < 1)
  have hL : Summable fun x => ‖L x‖ :=
    (uvSectionPlaneLine_l1_le H g JetMultiIndex.zero JetMultiIndex.zero).1
  have hConv : (∑ y : Q[d.T], E (y - z) * C (q - y)) =
      uvKernelCosetSum Γ (uvKernelTwist (d.G.flavorTwist O g)
        (uvKernelConv (uvKernelTwist phase⁻¹ K) (uvKernelConv R L))) (q - z) := by
    have h := uvSection_shortExteriorAbsorption_periodize d.T τ phase hτ hphase K (uvKernelConv R L)
      hK (uvKernelConv_l1 hR hL).1 (q - z)
    simp_rw [E, uvSection_shortActualExternal_eq_cosetSum d]
    refine (Fintype.sum_equiv (Equiv.subLeft q) _ _ (fun y => ?_)).trans h
    simp only [Equiv.subLeft_apply, show q - z - (q - y) = y - z by abel]
    rfl
  rw [uvSection_shortNativeWhiteReceiver_eq_convolution d.G d.frame O hM H d.nativeIx (P.cut d.i) hr]
  congr 1
  change (∑ y : Q[d.T], E (y - z) * ((if a = none ∧ q = y then 1 else 0) - c * C (q - y))) = _
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm (E _) c, ← Finset.mul_sum, hConv]
  congr 1
  by_cases ha : a = none <;> simp [ha, mul_ite, Finset.sum_ite_eq]

/-- The black exterior lift converges to the convolution against the
reduced resolvent, with the phase of the actual lifted ket. -/
theorem uvSection_shortBlackLift_tendsto_resolvent
    (S : PhysicalDispersionSetup) (O : AdaptedInfraredCutoffData) (M : ℝ)
    (hM : VacuumPlanarMemberInverseReserves S O M)
    (m : Finset Pt → ℕ) (ix : (V : Finset Pt) → Fin (m V) ≃ JetLeg × V)
    (A : Pt → ℂ) (hA : Summable (fun z => ‖A z‖)) (f : Fin 2) (x : Pt) :
    let phase (g : Fin 2) := vacuumPlanarSpatial_jetPhase O.shell.p (jetBlackLabel g)
    let R := uvKernelRes (fun z => -uvSectionReducedKernel S O f z)
    Tendsto (fun V : Finset Pt =>
      if hx : x ∈ V then
        ∑ g : Fin 2, ∑ z : V, (A z.val * phase g z.val) *
          (1 + vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V) *
            (vacuumPlanarSpatial_windowCompensator S V (ix V)).transpose)⁻¹
            ((ix V).symm ((jetBlackLabel g, JetMultiIndex.zero), z))
            ((ix V).symm ((jetBlackLabel f, JetMultiIndex.zero), ⟨x, hx⟩))
      else 0) atTop (𝓝 (∑' z, (A z * phase f z) * R (z - x))) := by
  classical
  intro phase R
  let entry (V : Finset Pt) (g : Fin 2) (z : V) : ℂ :=
    if hx : x ∈ V then
      (1 + vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V) *
        (vacuumPlanarSpatial_windowCompensator S V (ix V)).transpose)⁻¹
        ((ix V).symm ((jetBlackLabel g, JetMultiIndex.zero), z))
        ((ix V).symm ((jetBlackLabel f, JetMultiIndex.zero), ⟨x, hx⟩))
    else 0
  let column (g : Fin 2) (z : Pt) := if g = f then R (z - x) else 0
  let coef (g : Fin 2) (z : Pt) := A z * phase g z
  have hcoef (g : Fin 2) : Summable fun z => ‖coef g z‖ := by
    simpa only [coef, norm_mul, show ∀ z, ‖phase g z‖ = 1 from
      fun _ => Complex.norm_exp_I_mul_ofReal _, mul_one] using hA
  have hlim (g : Fin 2) (z : Pt) :
      Tendsto (fun V : Finset Pt => if hz : z ∈ V then entry V g ⟨z, hz⟩ else 0)
        atTop (𝓝 (column g z)) := by
    by_cases hg : g = f
    · subst g
      simpa only [entry, column, R, uvSectionReducedKernel, ite_true] using uvSection_blackReceive_tendsto S O M hM 0 m ix f f z x
    · simpa only [entry, column, hg, ite_false] using uvSection_blackReceive_tendsto S O M hM 0 m ix g f z x
  have hbound (V : Finset Pt) (g : Fin 2) (z : V) : ‖entry V g z‖ ≤ 2 := by
    unfold entry
    split_ifs with hx
    · let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V (ix V)
      have hBlack (u : Fin 2) : infraredLabelFlavor (jetBlackLabel u) = u := by
        fin_cases u <;> decide
      have hWhite (u : Fin 2) : infraredLabelFlavor (jetWhiteLabel u) = u := by
        fin_cases u <;> decide
      have hCross (x y : V) (u v : Fin 2) (a : JetMultiIndex) (huv : u ≠ v) :
          C ((ix V).symm ((jetBlackLabel u, JetMultiIndex.zero), x))
            ((ix V).symm ((jetWhiteLabel v, a), y)) = 0 := by
        simp only [C, vacuumPlanarSpatial_sectionCutoffMatrix, Equiv.apply_symm_apply,
          sourceRGShellPairing, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing,
          hBlack, hWhite, huv, and_false, ite_false]
      have hD (u : Fin 2) : (1 + Matrix.of (fun x y : V =>
          ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient S u a *
            C ((ix V).symm ((jetBlackLabel u, JetMultiIndex.zero), x))
              ((ix V).symm ((jetWhiteLabel u, a.elim JetMultiIndex.zero JetMultiIndex.unit), y))) :
          Matrix V V ℂ) =
          1 + Matrix.of (fun x y : V => uvSectionReducedKernel S O u (x.val - y.val)) := by
        apply congrArg ((1 : Matrix V V ℂ) + ·)
        ext x y
        simp only [Matrix.of_apply, C, vacuumPlanarSpatial_sectionCutoffMatrix,
          Equiv.apply_symm_apply]
        have hTranslate (a : JetMultiIndex) :
            (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
                ((jetBlackLabel u, JetMultiIndex.zero), x.val) ((jetWhiteLabel u, a), y.val) =
              (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).value
                ((jetBlackLabel u, JetMultiIndex.zero), x.val - y.val) ((jetWhiteLabel u, a), 0) := by
          simpa only [sub_add_cancel, zero_add] using
            (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)).translate y.val
              ((jetBlackLabel u, JetMultiIndex.zero), x.val - y.val) ((jetWhiteLabel u, a), 0)
        simp_rw [hTranslate]
        exact vacuumPlanarSpatial_compensatedLine_eq_inverse O (vacuumPlanarSectionDiagonal O 0)
          S u (x.val - y.val) (vacuumPlanarSpatial_sectionDiagonal_white_integrable S O hM 0 u)
      obtain ⟨hentry, _⟩ := uvSection_blackReceive_entries S V (ix V) C hCross (fun u => by
        change (1 + Matrix.of (fun x y : V =>
          ∑ a : Option (Fin 2), lastMode_compensatingJetCoefficient S u a *
            C ((ix V).symm ((jetBlackLabel u, JetMultiIndex.zero), x))
              ((ix V).symm ((jetWhiteLabel u, a.elim JetMultiIndex.zero JetMultiIndex.unit), y)))).det ≠ 0
        rw [hD]
        exact ((hM 0 u).2.2.2.2.2.2 V).1)
      rw [hentry (z, g) (⟨x, hx⟩, f)]
      dsimp only [Prod.fst, Prod.snd]
      split_ifs with hgf
      · subst g
        rw [hD]
        obtain ⟨_, _, hs, hm, -⟩ := hM 0 f
        exact uvKernel_finiteInverse_entry_le hs hm V z ⟨x, hx⟩
      · simp
    · simp
  have hsum := tendsto_finsetSum (Finset.univ : Finset (Fin 2)) fun g _ =>
    vacuumPlanarSpatial_outgoingLift_tendsto (coef g) (fun V => entry V g) (column g)
      2 (by norm_num) (hcoef g) (fun V z => hbound V g z) (hlim g)
  have htarget : (∑ g : Fin 2, ∑' z, coef g z * column g z) =
      ∑' z, (A z * phase f z) * R (z - x) := by
    convert Finset.sum_ite_eq' Finset.univ f (fun g => ∑' z, coef g z * R (z - x)) using 1
    · apply Finset.sum_congr rfl
      intro g _
      by_cases hg : g = f <;> simp [column, hg]
    · simp [coef]
  rw [htarget] at hsum
  refine hsum.congr fun V => ?_
  by_cases hx : x ∈ V <;> simp [coef, entry, hx]

/-- The signed native lift differs from the principal lift by reciprocal
colour scalars. These scalars cancel on a balanced emitting history. -/
theorem uvSection_shortNativeLift_reciprocalColourGauge
    (T : RGTorusShape) (y : Fin 3 → ℂ) {s : ℝ} (hs : 0 < s) :
    let f := lastModeFourierNormalization T
    let N : ℂ := Fintype.card X[T]
    let V : ℂ := Fintype.card Q[T]
    let A : ℂ := Real.sqrt s
    let c := torusFirstStepModeGauge y
    ∃ u : ℂ, u ≠ 0 ∧
      -(f * N⁻¹) = u * (c * A⁻¹) ∧
      -(V * (f⁻¹ * c)) = u⁻¹ * A := by
  intro f N V A c
  have hcard : Fintype.card Q[T] = Fintype.card X[T] :=
    Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hV : V = N := congrArg (fun n : ℕ => (n : ℂ)) hcard
  have hN : N ≠ 0 := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos (α := X[T])).ne'
  have hf : f ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply (Real.sqrt_pos.2 _).ne'
    exact_mod_cast (Fintype.card_pos (α := Q[T]))
  have hA : A ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hs).ne'
  have hc : c ≠ 0 := Complex.exp_ne_zero _
  refine ⟨-(f * N⁻¹) * A * c⁻¹, mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hf (inv_ne_zero hN))) hA)
      (inv_ne_zero hc), ?_, ?_⟩
  · field_simp
  · rw [hV]
    field_simp

private theorem uvSection_shortLift_entry
    (V : Finset Pt) {m : ℕ} (ix : Fin m ≃ JetLeg × V)
    (p : Fin 2 → ℝ × ℝ) (c : Fin 2) (A : V → ℂ)
    (R : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    let L : Matrix (Fin 1) (Fin m) ℂ :=
      vacuumPlanarSpatial_sectionLiftWeights V ix p c (fun (_ : Fin 1) => A)
    let B : Matrix (Fin 1) (Fin m) ℂ := L * R
    B 0 i =
      ∑ g : Fin 2, ∑ z : V,
        let l := vacuumPlanarSpatial_flavorColor (g, c)
        (A z * vacuumPlanarSpatial_jetPhase p l z.val) *
          R (ix.symm ((l, JetMultiIndex.zero), z)) i := by
  classical
  intro L B
  change (∑ u, L 0 u * R u i) = _
  simp only [L, vacuumPlanarSpatial_sectionLiftWeights, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro g _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  simp [ite_mul]

/-- The actual principal black zero-jet receiver has the explicit reduced
resolvent convolution as its limit on the physical product filter. -/
theorem uvSection_shortPrincipalBlackReceiver_tendsto
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (x : Pt) :
    let O := P.O d.i d.y
    let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    let z₀ := torusFirstStepModeCoordinates owner
    let A (z : Pt) := (Real.sqrt P.C.scale : ℂ) * (P.K d.i).externalKernel d.y (z₀ - z)
    let R := uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup (P.fast d.i) d.y) O g z)
    Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (i, 1) ((jetBlackLabel g, JetMultiIndex.zero), ⟨x, hx⟩)
      else 0) 𝓕
      (𝓝 (torusFirstTreesWhiteSiteGauge d.G.twist owner *
        ∑' z, (A z * vacuumPlanarSpatial_jetPhase O.shell.p (jetBlackLabel g) z) * R (z - x))) := by
  intro O owner z₀ A R
  let K := (P.K d.i).externalKernel d.y
  have hK : Summable fun z => ‖K z‖ := by
    apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      positivity [P.C.externalExponent_pos]))
  have hA : Summable fun z => ‖A z‖ := by
    have hs := hK.comp_injective (i := fun z => z₀ - z) (fun z y h => sub_right_inj.mp h)
    simpa only [A, K, norm_mul, Function.comp_apply] using hs.mul_left ‖(Real.sqrt P.C.scale : ℂ)‖
  have hV : Tendsto (fun t : Window => uvFieldPlanarSectionSites d.sites t.1) 𝓕 atTop :=
    tendsto_atTop.2 (uvFieldPlanarSectionSites_eventually_contains d.sites)
  have hlim := uvSection_shortBlackLift_tendsto_resolvent (sourceFastSetup (P.fast d.i) d.y)
    O M hM (fun V => Fintype.card (JetLeg × V)) (fun _ => (Fintype.equivFin _).symm) A hA g x
  refine ((hlim.comp hV).const_mul (torusFirstTreesWhiteSiteGauge d.G.twist owner)).congr' ?_
  filter_upwards [uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution d (i, 1)] with t ht
  by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
  · simp only [Function.comp_apply, hx, dite_true]
    rw [ht]
    have hblack : (jetBlackLabel g).val % 2 = 0 := by fin_cases g <;> decide
    simp only [hblack, one_ne_zero, ite_false, owner, A, z₀, O]
    apply congrArg (fun q : ℂ => torusFirstTreesWhiteSiteGauge d.G.twist
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)) * q)
    let V := uvFieldPlanarSectionSites d.sites t.1
    let ix := (Fintype.equivFin (JetLeg × V)).symm
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator (sourceFastSetup (P.fast d.i) d.y) V ix
    have hg (g : Fin 2) : vacuumPlanarSpatial_flavorColor (g, 0) = jetBlackLabel g := by
      fin_cases g <;> rfl
    symm
    simpa only [hg] using uvSection_shortLift_entry V ix O.shell.p 0
      (fun z => A z.val) (1 + C * J.transpose)⁻¹
      (ix.symm ((jetBlackLabel g, JetMultiIndex.zero), ⟨x, hx⟩))
  · simp [Function.comp_apply, hx]

/-- The actual principal white receiver converges with the original Fermi
phase and the first-order entry of the white absorbing column. -/
theorem uvSection_shortPrincipalWhiteReceiver_tendsto
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ sc Ci Cg)
    (i : Fin (Fintype.card X[d.T])) (f : Fin 2) (a : Option (Fin 2)) (x : Pt) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    let z₀ := torusFirstStepModeCoordinates owner
    let A (z : Pt) := (Real.sqrt P.C.scale : ℂ)⁻¹ * (P.K d.i).externalKernel d.y (z - z₀)
    let L := uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero
    let R := uvKernelRes (fun z => -uvSectionReducedKernel S O f z)
    let column (z : Pt) (g : Fin 2) :=
      (if f = g ∧ a = none ∧ x = z then (1 : ℂ) else 0) -
        (if f = g then lastMode_compensatingJetCoefficient S f a * uvKernelConv R L (x - z) else 0)
    Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (i, 0)
          ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩)
      else 0) 𝓕 (𝓝 (torusFirstTreesBlackSiteGauge d.G.twist owner *
        ∑ g : Fin 2, ∑' z, (A z * vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel g) z) *
          column z g)) := by
  intro O S owner z₀ A L R column
  let K := (P.K d.i).externalKernel d.y
  have hK : Summable fun z => ‖K z‖ := by
    apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      positivity [P.C.externalExponent_pos]))
  have hA : Summable fun z => ‖A z‖ := by
    have hs := hK.comp_injective (i := fun z => z - z₀) (fun z y h => sub_left_inj.mp h)
    simpa only [A, K, norm_mul, Function.comp_apply] using hs.mul_left ‖(Real.sqrt P.C.scale : ℂ)⁻¹‖
  have hV : Tendsto (fun t : Window => uvFieldPlanarSectionSites d.sites t.1) 𝓕 atTop :=
    tendsto_atTop.2 (uvFieldPlanarSectionSites_eventually_contains d.sites)
  have hlim := uvSection_whiteReceiverLift_tendsto S O M hM H
    (fun V => Fintype.card (JetLeg × V)) (fun _ => (Fintype.equivFin _).symm) A hA f a x
  refine ((hlim.comp hV).const_mul (torusFirstTreesBlackSiteGauge d.G.twist owner)).congr' ?_
  filter_upwards [uvSectionS8PrincipalReceiver_eventually_eq_colourConvolution d (i, 0)] with t ht
  by_cases hx : x ∈ uvFieldPlanarSectionSites d.sites t.1
  · simp only [Function.comp_apply, hx, dite_true]
    rw [ht]
    have hwhite : (jetWhiteLabel f).val % 2 ≠ 0 := by fin_cases f <;> decide
    simp only [eq_self, true_iff, ite_eq_left hwhite, ite_true, owner, A, z₀, O]
    apply congrArg (fun q : ℂ => torusFirstTreesBlackSiteGauge d.G.twist
      (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)) * q)
    let V := uvFieldPlanarSectionSites d.sites t.1
    let ix := (Fintype.equivFin (JetLeg × V)).symm
    let C := vacuumPlanarSpatial_sectionCutoffMatrix O 0 V ix
    let J := vacuumPlanarSpatial_windowCompensator S V ix
    have hg (g : Fin 2) : vacuumPlanarSpatial_flavorColor (g, 1) = jetWhiteLabel g := by
      fin_cases g <;> rfl
    symm
    simpa only [hg, ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply] using
      uvSection_shortLift_entry V ix O.shell.p 1 (fun z => A z.val)
        ((1 + J.transpose * C).transpose)⁻¹
        (ix.symm ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩))
  · simp [Function.comp_apply, hx]

/-- For a black receiver, reversing the displacement in the plane row
reverses the image character and the quotient displacement together. -/
theorem uvSection_shortReceiver_reflectedPeriodization
    (Γ : AddSubgroup Pt) (τ : AddChar Pt ℂ) (row : Pt → ℂ) (owner : Pt) (q : Pt ⧸ Γ) :
    let x := infraredTorusImageEquiv Γ (q, 0)
    (τ⁻¹) x *
        infraredTwistedPeriodization Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
          (fun z => row (owner - z)) q =
      (τ⁻¹) owner * uvKernelCosetSum Γ (uvKernelTwist τ row) ((owner : Pt ⧸ Γ) - q) := by
  intro x
  have hx : (x : Pt ⧸ Γ) = q := infraredTorusImageEquiv_quotient Γ q 0
  have hd : ((owner - x : Pt) : Pt ⧸ Γ) = (owner : Pt ⧸ Γ) - q := by
    rw [QuotientAddGroup.mk_sub, hx]
  rw [← hd, uvKernelCosetSum_mk, infraredTwistedPeriodization, ← tsum_mul_left, ← tsum_mul_left]
  rw [← (Equiv.neg Γ).tsum_eq
    (fun γ : Γ => (τ⁻¹) x * (((τ⁻¹).compAddMonoidHom Γ.subtype) γ *
      row (owner - infraredTorusImageEquiv Γ (q, γ))))]
  apply tsum_congr
  intro γ
  rw [infraredTorusImageEquiv_add]
  change (τ⁻¹) x * ((τ⁻¹) (-γ.val) * row (owner - (x + -γ.val))) =
    (τ⁻¹) owner * (τ (owner - x + γ.val) * row (owner - x + γ.val))
  rw [show owner - (x + -γ.val) = owner - x + γ.val by abel]
  simp only [AddChar.inv_apply, neg_neg, ← mul_assoc]
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    show -owner + (owner - x + γ.val) = -x + γ.val by abel]

/-- A black zero-jet native receiver at the pin spends the nonzero images of
its full exterior convolution, evaluated at the selected emitting owner. -/
theorem uvSection_shortNativeBlackReceiver_rootImage_le
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    {a A : ℝ} (ha : 0 ≤ a) (i : Fin (Fintype.card X[d.T])) (g : Fin 2) :
    let O := P.O d.i d.y
    let q := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let K := (P.K d.i).externalKernel d.y
    let R := uvKernelRes (fun x => -uvSectionReducedKernel
      (sourceFastSetup d.frame.family d.frame.member) O g x)
    let row := uvKernelConv (uvKernelTwist phase⁻¹ K) R
    let u : ℂ := -(↑(Fintype.card Q[d.T]) * ((lastModeFourierNormalization d.T)⁻¹ *
      torusFirstStepModeGauge d.G.twist))
    momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole d.T / 4 →
    Summable (fun z => jetKernelOneStepLineWeight a (s.val / 2) z * ‖row z‖) →
    (∑' z, jetKernelOneStepLineWeight a (s.val / 2) z * ‖row z‖) ≤ A →
    ‖uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 1) ((jetBlackLabel g, JetMultiIndex.zero), 0) -
      u * (d.G.flavorTwist O g q * row q)‖ ≤
      ‖u‖ * (A * Real.exp (-a * Real.sqrt ((s.val / 2) *
        (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2))))) := by
  intro O q phase K R row u hshort hsum hmass
  have hq : (q : Q[d.T]) = torusFirstStepModeQuotientEquiv d.T (rgBerezinCoordinateIndex d.T i) := by
    rw [← torusFirstStepModeQuotientEquiv_mk]
    apply congrArg (torusFirstStepModeQuotientEquiv d.T)
    exact physicalT3_uvMatchedSiteLift_project d.T 0 _
  have hτ : ∀ z, ‖d.G.flavorTwist O g z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
      (torusFirstStepOrientationCharacter d.G.twist)⁻¹
      (fun z => torusFirstStepOrientationCharacter_norm d.G.twist (-z)) g
  rw [uvSection_shortNativeBlackReceiver_eq_periodized d hr hM H, sub_zero, ← hq]
  change ‖u * uvKernelCosetSum (torusFirstStepModePeriodLattice d.T)
      (uvKernelTwist (d.G.flavorTwist O g) row) (q : Q[d.T]) -
      u * (d.G.flavorTwist O g q * row q)‖ ≤ _
  rw [← mul_sub, norm_mul, uvKernelCosetSum_mk]
  exact mul_le_mul_of_nonneg_left
    (uvKernelCosetSum_rootImage_error_le d.T a s.val A ha s.property.le
      (d.G.flavorTwist O g) row hτ hsum hmass q hshort) (norm_nonneg _)

/-- A white native receiver at the pin spends the nonzero images of its
direct exterior term and its full absorbed correction with the jet coefficient. -/
theorem uvSection_shortNativeWhiteReceiver_rootImage_le
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    {a A B : ℝ} (ha : 0 ≤ a) (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (j : Option (Fin 2)) :
    let O := P.O d.i d.y
    let S := sourceFastSetup d.frame.family d.frame.member
    let q := -torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let τ := (torusFirstStepOrientationCharacter d.G.twist)⁻¹
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let K := (P.K d.i).externalKernel d.y
    let R := uvKernelRes (fun x => -uvSectionReducedKernel S O g x)
    let L := uvSectionPlaneLine O g JetMultiIndex.zero JetMultiIndex.zero
    let row := uvKernelConv (uvKernelTwist phase⁻¹ K) (uvKernelConv R L)
    let c := lastMode_compensatingJetCoefficient S g j
    let u : ℂ := -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹)
    let w := jetKernelOneStepLineWeight a (s.val / 2)
    momentumNorm (rgIntegerDisplacement q) ≤ vacuumTreeSystole d.T / 4 →
    Summable (fun z => w z * ‖K z‖) → (∑' z, w z * ‖K z‖) ≤ A →
    Summable (fun z => w z * ‖row z‖) → (∑' z, w z * ‖row z‖) ≤ B →
    ‖uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 0) ((jetWhiteLabel g, j.elim JetMultiIndex.zero JetMultiIndex.unit), 0) -
      u * ((if j = none then τ q * K q else 0) - c * (d.G.flavorTwist O g q * row q))‖ ≤
      ‖u‖ * ((A + ‖c‖ * B) * Real.exp (-a * Real.sqrt ((s.val / 2) *
        (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2))))) := by
  intro O S q τ phase K R L row c u w hshort hK hA hsum hB
  let Γ := torusFirstStepModePeriodLattice d.T
  let η := d.G.flavorTwist O g
  let decay := Real.exp (-a * Real.sqrt ((s.val / 2) * (3 * vacuumTreeSystole d.T / (4 * Real.sqrt 2))))
  let D := uvKernelCosetSum Γ (uvKernelTwist τ K) (q : Q[d.T])
  let C := uvKernelCosetSum Γ (uvKernelTwist η row) (q : Q[d.T])
  have hq : (q : Q[d.T]) = -torusFirstStepModeQuotientEquiv d.T (rgBerezinCoordinateIndex d.T i) := by
    rw [QuotientAddGroup.mk_neg, ← torusFirstStepModeQuotientEquiv_mk]
    apply congrArg (fun p : X[d.T] => -torusFirstStepModeQuotientEquiv d.T p)
    exact physicalT3_uvMatchedSiteLift_project d.T 0 _
  have hτ (z : Pt) : ‖τ z‖ = 1 := torusFirstStepOrientationCharacter_norm d.G.twist (-z)
  have hη : ∀ z, ‖η z‖ = 1 :=
    finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
      (torusFirstStepOrientationCharacter d.G.twist)⁻¹ hτ g
  have hD : ‖D - τ q * K q‖ ≤ A * decay := by
    dsimp only [D]
    rw [uvKernelCosetSum_mk]
    exact uvKernelCosetSum_rootImage_error_le d.T a s.val A ha s.property.le τ K hτ hK hA q hshort
  have hC : ‖C - η q * row q‖ ≤ B * decay := by
    dsimp only [C]
    rw [uvKernelCosetSum_mk]
    exact uvKernelCosetSum_rootImage_error_le d.T a s.val B ha s.property.le η row hη hsum hB q hshort
  have hδ : ‖(if j = none then D else 0) - (if j = none then τ q * K q else 0)‖ ≤ A * decay := by
    split_ifs
    · exact hD
    · simpa using (norm_nonneg _).trans hD
  rw [uvSection_shortNativeWhiteReceiver_eq_periodized d hr hM H, zero_sub, ← hq,
    uvSection_shortActualExternal_eq_cosetSum d]
  change ‖u * ((if j = none then D else 0) - c * C) -
    u * ((if j = none then τ q * K q else 0) - c * (η q * row q))‖ ≤
      ‖u‖ * ((A + ‖c‖ * B) * decay)
  rw [← mul_sub, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show (A + ‖c‖ * B) * decay = A * decay + ‖c‖ * (B * decay) by ring]
  rw [show ((if j = none then D else 0) - c * C) -
      ((if j = none then τ q * K q else 0) - c * (η q * row q)) =
      ((if j = none then D else 0) - (if j = none then τ q * K q else 0)) -
        c * (C - η q * row q) by ring]
  refine (norm_sub_le _ _).trans (add_le_add hδ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hC (norm_nonneg _)

/-- Part of the rate in a nonzero-image price can be retained as decay in the
pinned emitter displacement. The remaining rate pays for the torus systole. -/
theorem uvSection_shortRootReceiver_splitDecay_le
    (T : RGTorusShape) (q : Pt) (hq : momentumNorm (rgIntegerDisplacement q) ≤
      vacuumTreeSystole T / 4)
    {a c s M U : ℝ} (hc : 0 ≤ c) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hU : U ≤ M * Real.exp (-(a + c) * Real.sqrt ((s / 2) *
      (3 * vacuumTreeSystole T / (4 * Real.sqrt 2))))) :
    U ≤ (M * Real.exp (-a * Real.sqrt ((s / 2) *
        (3 * vacuumTreeSystole T / (4 * Real.sqrt 2))))) *
      Real.exp (-c * Real.sqrt ((s / 2) * ‖rgIntegerDisplacement q‖)) := by
  have hnorm (x : ℝ × ℝ) : ‖x‖ ≤ momentumNorm x := by
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs, momentumNorm]
    constructor
    · rw [← Real.sqrt_sq_eq_abs x.1]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← Real.sqrt_sq_eq_abs x.2]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hsystole := (uvVacuumTreeSystole_pos T).le
  have hsqrt : Real.sqrt 2 ≤ 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hratio : vacuumTreeSystole T / 4 ≤
      3 * vacuumTreeSystole T / (4 * Real.sqrt 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left hsqrt hsystole using 1 <;> ring
  have hdist := (hnorm _).trans (hq.trans hratio)
  have hroot := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hdist (div_nonneg hs (by norm_num : (0 : ℝ) ≤ 2)))
  refine hU.trans ?_
  rw [mul_assoc, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hM
  apply Real.exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left hroot hc]

/-- Pull the Fermi phase of the emitting site outside the reflected plane
convolution of the black receiver. -/
theorem uvSection_shortBlackPlaneProfile
    (phase : AddChar Pt ℂ) (K R : Pt → ℂ) (owner x : Pt) (A : ℂ) :
    (∑' z : Pt, (A * K (owner - z) * phase z) * R (z - x)) =
      (A * phase owner) * uvKernelConv (uvKernelTwist phase⁻¹ K) R (owner - x) := by
  rw [uvKernelConv, ← tsum_mul_left, ← (Equiv.addRight x).tsum_eq
    (fun z : Pt => (A * K (owner - z) * phase z) * R (z - x))]
  apply tsum_congr
  intro z
  change (A * K (owner - (z + x)) * phase (z + x)) * R (z + x - x) = _
  rw [add_sub_cancel_right, uvKernelTwist, AddChar.inv_apply]
  have hd : owner - x - z = owner - (z + x) := by abel
  rw [hd]
  have hphase : phase (z + x) = phase owner * phase (-(owner - (z + x))) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  rw [hphase]
  ring

/-- Pull the reciprocal Fermi phase of the emitting site outside the white
receiver's plane convolution. -/
theorem uvSection_shortWhitePlaneProfile
    (phase : AddChar Pt ℂ) (K R : Pt → ℂ) (owner x : Pt) (A : ℂ) :
    (∑' z : Pt, (A * K (z - owner) * (phase⁻¹) z) * R (x - z)) =
      (A * (phase⁻¹) owner) * uvKernelConv (uvKernelTwist phase⁻¹ K) R (x - owner) := by
  rw [uvKernelConv, ← tsum_mul_left]
  let e := (Equiv.neg Pt).trans (Equiv.addRight x)
  rw [← e.tsum_eq (fun z : Pt => (A * K (z - owner) * (phase⁻¹) z) * R (x - z))]
  apply tsum_congr
  intro z
  change (A * K ((-z + x) - owner) * (phase⁻¹) (-z + x)) * R (x - (-z + x)) = _
  rw [show x - (-z + x) = z by abel, uvKernelTwist,
    show x - owner - z = -z + x - owner by abel]
  have hphase : (phase⁻¹) (-z + x) =
      (phase⁻¹) owner * (phase⁻¹) (-z + x - owner) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  rw [hphase]
  ring

/-- In displacement coordinates, the black principal receiver has the same
plane convolution as the exact native periodization. -/
theorem uvSection_shortPrincipalBlackReceiver_tendsto_profile
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (x : Pt) :
    let O := P.O d.i d.y
    let q := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let R := uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup (P.fast d.i) d.y) O g z)
    Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (i, 1)
          ((jetBlackLabel g, JetMultiIndex.zero), ⟨x, hx⟩)
      else 0) 𝓕
      (𝓝 ((Real.sqrt P.C.scale : ℂ) * (d.G.flavorTwist O g q *
        uvKernelConv (uvKernelTwist phase⁻¹ K) R (q - x)))) := by
  intro O q K phase R
  have hPhase (z : Pt) : vacuumPlanarSpatial_jetPhase O.shell.p (jetBlackLabel g) z = phase z := by
    fin_cases g <;> simp [phase, vacuumPlanarSpatial_jetPhase, finiteVolumeJetChargeCharacter,
      jetLabelSign, infraredSignedMomentum, jetBlackLabel, infraredLabelFlavor,
      sourceMomentumDot, momentumPairing]
  have h := uvSection_shortPrincipalBlackReceiver_tendsto d hM i g x
  change Tendsto _ _ (𝓝 (torusFirstTreesWhiteSiteGauge d.G.twist
    (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)) *
    ∑' z, ((Real.sqrt P.C.scale : ℂ) * K (q - z) *
      vacuumPlanarSpatial_jetPhase O.shell.p (jetBlackLabel g) z) * R (z - x))) at h
  simp_rw [hPhase] at h
  rw [uvSection_shortBlackPlaneProfile] at h
  convert h using 2
  unfold CoefficientRgSampledPhysicalGrid.flavorTwist finiteVolumeBBFFlavorTwist
    torusFirstTreesWhiteSiteGauge
  change _ * ((phase q * (torusFirstStepOrientationCharacter d.G.twist)⁻¹ q) * _) =
    ((torusFirstStepOrientationCharacter d.G.twist q)⁻¹) * _
  rw [AddChar.inv_apply']
  ring

/-- The direct term and the absorbed term of a white receiving column use the
same twisted displacement profile. -/
theorem uvSection_shortWhitePlaneColumn
    (phase : AddChar Pt ℂ) (K R : Pt → ℂ) (owner x : Pt) (A c : ℂ)
    (j : Option (Fin 2))
    (hSum : Summable (fun z : Pt => (A * K (z - owner) * (phase⁻¹) z) * R (x - z))) :
    (∑' z : Pt, (A * K (z - owner) * (phase⁻¹) z) *
      ((if j = none ∧ x = z then 1 else 0) - c * R (x - z))) =
      (A * (phase⁻¹) owner) * ((if j = none then uvKernelTwist phase⁻¹ K (x - owner) else 0) -
        c * uvKernelConv (uvKernelTwist phase⁻¹ K) R (x - owner)) := by
  let f (z : Pt) := A * K (z - owner) * (phase⁻¹) z
  let g (z : Pt) := f z * (if j = none ∧ x = z then 1 else 0)
  have hzero (z : Pt) (hz : z ≠ x) : g z = 0 := by simp [g, Ne.symm hz]
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s := {x})
    simpa only [Finset.mem_singleton] using hzero
  have hterm (z : Pt) : f z * ((if j = none ∧ x = z then 1 else 0) - c * R (x - z)) =
      g z - c * (f z * R (x - z)) := by
    unfold g
    ring
  change (∑' z : Pt, f z * _) = _
  simp_rw [hterm]
  rw [hg.tsum_sub (hSum.mul_left c), tsum_mul_left, tsum_eq_single x hzero]
  change g x - c * (∑' z : Pt, (A * K (z - owner) * (phase⁻¹) z) * R (x - z)) = _
  rw [uvSection_shortWhitePlaneProfile]
  have hphase : (phase⁻¹) x = (phase⁻¹) owner * (phase⁻¹) (x - owner) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    abel
  by_cases hj : j = none
  · simp only [g, f, hj, and_self, if_true, mul_one, uvKernelTwist, hphase]
    ring
  · simp only [g, hj, false_and, if_false, mul_zero]
    ring

/-- In displacement coordinates, the white principal receiver has the exact
plane profile of the native direct term and its absorbed correction. -/
theorem uvSection_shortPrincipalWhiteReceiver_tendsto_profile
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup (P.fast d.i) d.y) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (vacuumPlanarSectionDiagonal (P.O d.i d.y) 0))
      κ sc Ci Cg)
    (i : Fin (Fintype.card X[d.T])) (f : Fin 2) (a : Option (Fin 2)) (x : Pt) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let owner := uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i)
    let q := torusFirstStepModeCoordinates owner
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel f) (O.shell.p f)
    let R := uvKernelRes (fun z => -uvSectionReducedKernel S O f z)
    let L := uvSectionPlaneLine O f JetMultiIndex.zero JetMultiIndex.zero
    let c := lastMode_compensatingJetCoefficient S f a
    Tendsto (fun t : Window =>
      if hx : x ∈ uvFieldPlanarSectionSites d.sites t.1 then
        (uvSectionS8PrincipalMatrixData d t).2 (i, 0)
          ((jetWhiteLabel f, a.elim JetMultiIndex.zero JetMultiIndex.unit), ⟨x, hx⟩)
      else 0) 𝓕
      (𝓝 ((torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹) *
        ((d.G.flavorTwist O f)⁻¹ q *
          ((if a = none then uvKernelTwist phase⁻¹ K (x - q) else 0) -
            c * uvKernelConv (uvKernelTwist phase⁻¹ K) (uvKernelConv R L) (x - q))))) := by
  intro O S owner q K phase R L c
  let A : ℂ := (Real.sqrt P.C.scale : ℂ)⁻¹
  have hPhase (z : Pt) : vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel f) z =
      (phase⁻¹) z := by
    rw [AddChar.inv_apply]
    fin_cases f <;>
      simp [phase, vacuumPlanarSpatial_jetPhase, finiteVolumeJetChargeCharacter,
        jetLabelSign, infraredSignedMomentum, jetBlackLabel, jetWhiteLabel, infraredLabelFlavor,
        sourceMomentumDot, momentumPairing, rgIntegerDisplacement] <;> ring_nf
  have hK : Summable fun z : Pt => ‖K z‖ := by
    apply ((P.K d.i).external_summable d.y).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro z
    exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (by
      positivity [P.C.externalExponent_pos]))
  obtain ⟨hred, hsmall⟩ := uvReducedKernel_neg_l1 hM f
  obtain ⟨hR, _⟩ := uvKernelRes_l1 hred hsmall (by norm_num : (1 / 2 : ℝ) < 1)
  have hL : Summable (fun z => ‖L z‖) :=
    (uvSectionPlaneLine_l1_le H f JetMultiIndex.zero JetMultiIndex.zero).1
  have hK' := hK.comp_injective (i := fun z => z - q) (fun z y h => sub_left_inj.mp h)
  have hRL := (uvKernelConv_l1 hR hL).1.comp_injective
    (i := fun z => x - z) (fun z y h => sub_right_inj.mp h)
  have hSum : Summable (fun z : Pt =>
      (A * K (z - q) * (phase⁻¹) z) * uvKernelConv R L (x - z)) := by
    apply Summable.of_norm
    have hUnit (z : Pt) : ‖(phase⁻¹) z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    have hprod := hK'.mul_of_nonneg hRL (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hdiag := hprod.comp_injective (i := fun z : Pt => (z, z))
      (fun z w h => congrArg Prod.fst h)
    simpa only [norm_mul, hUnit, mul_one, one_mul, mul_assoc, Function.comp_apply] using hdiag.mul_left ‖A‖
  have h := uvSection_shortPrincipalWhiteReceiver_tendsto d hM H i f a x
  change Tendsto _ _ (𝓝 (torusFirstTreesBlackSiteGauge d.G.twist owner *
    ∑ g : Fin 2, ∑' z : Pt, (A * K (z - q) *
      vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel g) z) *
        ((if f = g ∧ a = none ∧ x = z then 1 else 0) -
          (if f = g then c * uvKernelConv R L (x - z) else 0)))) at h
  have hdrop (g : Fin 2) (_ : g ∈ Finset.univ) (hg : g ≠ f) :
      (∑' z : Pt, (A * K (z - q) *
        vacuumPlanarSpatial_jetPhase O.shell.p (jetWhiteLabel g) z) *
        ((if f = g ∧ a = none ∧ x = z then 1 else 0) -
          (if f = g then c * uvKernelConv R L (x - z) else 0))) = 0 := by
    simp [Ne.symm hg]
  rw [Finset.sum_eq_single f hdrop (by simp)] at h
  simp only [true_and, ite_true, hPhase] at h
  rw [uvSection_shortWhitePlaneColumn phase K (uvKernelConv R L) q x A c a hSum] at h
  convert h using 2
  unfold CoefficientRgSampledPhysicalGrid.flavorTwist finiteVolumeBBFFlavorTwist
    torusFirstTreesBlackSiteGauge
  change _ * (((phase * (torusFirstStepOrientationCharacter d.G.twist)⁻¹)⁻¹) q * _) =
    (torusFirstStepModeGauge d.G.twist * torusFirstStepOrientationCharacter d.G.twist q) *
      ((A * (phase⁻¹) q) * _)
  simp only [AddChar.inv_apply', AddChar.mul_apply, mul_inv_rev, inv_inv]
  ring

/-- The native and principal absorption profiles use one setup on the
selected member. -/
theorem uvSection_shortReceiver_setup_eq
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) :
    sourceFastSetup d.frame.family d.frame.member = sourceFastSetup (P.fast d.i) d.y := by
  have hTransport (A B : DressedDispersionSourceFastFamily) (h : A = B)
      (u : DressedSourceParameter A.s₀.val A.bStar) (v : DressedSourceParameter B.s₀.val B.bStar)
      (hv : Eq.mp (congrArg (fun f : DressedDispersionSourceFastFamily =>
        DressedSourceParameter f.s₀.val f.bStar) h) u = v) :
      sourceFastSetup A u = sourceFastSetup B v := by
    subst B
    subst v
    rfl
  exact hTransport d.frame.family (P.fast d.i) d.hFrameFamily d.frame.member d.y d.hFrameMember

/-- With the free black leg gauge removed, the principal images give
the native coset profile at the reflected displacement. -/
theorem uvSection_shortBlackFreeReceiver_periodization
    (Γ : AddSubgroup Pt) (τ : AddChar Pt ℂ)
    (row : Pt → ℂ) (owner : Pt) (q : Pt ⧸ Γ) :
    let x := infraredTorusImageEquiv Γ (q, 0)
    infraredTwistedPeriodization Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
      (fun z => τ owner * row (owner - z)) q / τ x =
      uvKernelCosetSum Γ (uvKernelTwist τ row) ((owner : Pt ⧸ Γ) - q) := by
  intro x
  have h := uvSection_shortReceiver_reflectedPeriodization Γ τ row owner q
  dsimp only at h
  have hone : τ owner * (τ⁻¹) owner = 1 := by
    rw [← AddChar.mul_apply, mul_inv_cancel, AddChar.one_apply]
  change (∑' γ : Γ, ((τ⁻¹).compAddMonoidHom Γ.subtype) γ *
    (τ owner * row (owner - infraredTorusImageEquiv Γ (q, γ)))) / τ x = _
  simp_rw [mul_left_comm _ (τ owner)]
  rw [tsum_mul_left, div_eq_mul_inv, mul_assoc, ← AddChar.inv_apply', mul_comm _ ((τ⁻¹) x)]
  change τ owner * ((τ⁻¹) x * infraredTwistedPeriodization Γ
    ((τ⁻¹).compAddMonoidHom Γ.subtype) (fun z => row (owner - z)) q) = _
  rw [h, ← mul_assoc, hone, one_mul]

/-- With the free white leg gauge removed, the principal images give
the native coset profile at the forward displacement. -/
theorem uvSection_shortWhiteFreeReceiver_periodization
    (Γ : AddSubgroup Pt) (τ : AddChar Pt ℂ)
    (row : Pt → ℂ) (owner : Pt) (q : Pt ⧸ Γ) :
    let x := infraredTorusImageEquiv Γ (q, 0)
    infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
      (fun z => (τ⁻¹) owner * row (z - owner)) q / (τ⁻¹) x =
      uvKernelCosetSum Γ (uvKernelTwist τ row) (q - (owner : Pt ⧸ Γ)) := by
  intro x
  have h := uvSection_shortReceiver_shiftedPeriodization Γ 1 τ row owner q
  dsimp only at h
  simp only [mul_one, AddChar.one_apply, one_mul] at h
  have hone : (τ⁻¹) owner * τ owner = 1 := by
    rw [← AddChar.mul_apply, inv_mul_cancel, AddChar.one_apply]
  change (∑' γ : Γ, (τ.compAddMonoidHom Γ.subtype) γ *
    ((τ⁻¹) owner * row (infraredTorusImageEquiv Γ (q, γ) - owner))) / (τ⁻¹) x = _
  simp_rw [mul_left_comm _ ((τ⁻¹) owner)]
  rw [tsum_mul_left, div_eq_mul_inv, mul_assoc, ← AddChar.inv_apply', inv_inv, mul_comm _ (τ x)]
  change (τ⁻¹) owner * (τ x * infraredTwistedPeriodization Γ
    (τ.compAddMonoidHom Γ.subtype) (fun z => row (z - owner)) q) = _
  rw [h, ← mul_assoc, hone, one_mul]

/-- When the free receiving factors agree, the entire receiving-mark sum is
paid at the inverse pin. -/
theorem uvSection_shortReceiverMarks_chartSum_le_of_free_eq
    {A B : Type*} [Fintype A] [Fintype B] [Zero B] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1)))
    (jetWeight : A → ℝ) (hw : ∀ a, 0 ≤ jetWeight a)
    (physical principal : Fin (n + 1) → A × B → ℂ)
    (major : Fin (n + 1) → A × B → ℝ)
    (hPhysical : ∀ j x, ‖physical j x‖ ≤ major j x)
    (hPrincipal : ∀ j x, ‖principal j x‖ ≤ major j x)
    (hFree : ∀ j, j ≠ σ.symm 0 → ∀ x, physical j x = principal j x)
    (defect : A × B → ℝ)
    (hDefect : ∀ x, ‖physical (σ.symm 0) x - principal (σ.symm 0) x‖ ≤ defect x) :
    (∑ i : Fin (n + 1), ∑ l : (Fin (n + 1) → A) × (Fin n → B),
      (∏ j, jetWeight (l.1 (σ j))) *
        ‖outerFirstChangedFactor
          (fun j => physical j (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j)))
          (fun j => principal j (l.1 (σ j), Fin.cons (α := fun _ => B) 0 l.2 (σ j))) i‖) ≤
      (∑ a : A, jetWeight a * defect (a, 0)) *
        ∏ j : Fin n, ∑ x : A × B, jetWeight x.1 * major (σ.symm j.succ) x := by
  classical
  rw [Finset.sum_eq_single (σ.symm 0)]
  · have h := uvSection_shortReceiverMark_chartSum_le σ (σ.symm 0) jetWeight hw physical
      principal major hPhysical hPrincipal defect hDefect
    have hne (j : Fin n) : σ.symm j.succ ≠ σ.symm 0 := fun h =>
      Fin.succ_ne_zero j (σ.symm.injective h)
    simpa only [if_pos rfl, if_true, if_neg (hne _)] using h
  · intro i _ hi
    apply Finset.sum_eq_zero
    intro l _
    rw [outerFirstChangedFactor_eq_zero_of_eq _ _ i (hFree i hi _), norm_zero, mul_zero]
  · simp

/-- The actual black receiver at a free slot agrees with the periodized
principal plane profile after removing the same leg gauge and the reciprocal
colour normalization. -/
theorem uvSection_shortBlackFreeReceiver_eq_native
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (q : Q[d.T]) (u : ℂ)
    (hu : u * (Real.sqrt P.C.scale : ℂ) =
      -(↑(Fintype.card Q[d.T]) *
        ((lastModeFourierNormalization d.T)⁻¹ * torusFirstStepModeGauge d.G.twist))) :
    let O := P.O d.i d.y
    let Γ := torusFirstStepModePeriodLattice d.T
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let τ := d.G.flavorTwist O g
    let R := uvKernelRes (fun z => -uvSectionReducedKernel (sourceFastSetup (P.fast d.i) d.y) O g z)
    let profile := uvKernelConv (uvKernelTwist phase⁻¹ K) R
    u * infraredTwistedPeriodization Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
        (fun x => (Real.sqrt P.C.scale : ℂ) * (τ owner * profile (owner - x))) q =
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 1) ((jetBlackLabel g, JetMultiIndex.zero), q) /
        finiteVolumeBBFLegGauge Γ (d.G.flavorTwist O) (jetBlackLabel g) q := by
  intro O Γ owner K phase τ R profile
  have howner : (owner : Q[d.T]) = torusFirstStepModeQuotientEquiv d.T (rgBerezinCoordinateIndex d.T i) := by
    rw [← torusFirstStepModeQuotientEquiv_mk]
    apply congrArg (torusFirstStepModeQuotientEquiv d.T)
    exact physicalT3_uvMatchedSiteLift_project d.T 0 _
  let x := infraredTorusImageEquiv Γ (q, 0)
  have hne : τ x ≠ 0 := by
    have ht := finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
      (torusFirstStepOrientationCharacter d.G.twist)⁻¹
      (fun z => torusFirstStepOrientationCharacter_norm d.G.twist (-z)) g x
    exact norm_ne_zero_iff.mp (by rw [show ‖τ x‖ = 1 from ht]; norm_num)
  have hg : finiteVolumeBBFLegGauge Γ (d.G.flavorTwist O) (jetBlackLabel g) q =
      (τ x)⁻¹ := by
    fin_cases g <;> rfl
  have hFree := uvSection_shortBlackFreeReceiver_periodization Γ τ profile owner q
  change infraredTwistedPeriodization Γ ((τ⁻¹).compAddMonoidHom Γ.subtype)
      (fun z => τ owner * profile (owner - z)) q / τ x = _ at hFree
  rw [uvSection_shortNativeBlackReceiver_eq_periodized d hr hM H,
    uvSection_shortReceiver_setup_eq, hg, ← howner, ← hu]
  change u * _ = _ * uvKernelCosetSum Γ (uvKernelTwist τ profile) ((owner : Q[d.T]) - q) / _
  rw [← hFree]
  unfold infraredTwistedPeriodization
  simp_rw [mul_left_comm _ (Real.sqrt P.C.scale : ℂ), tsum_mul_left]
  field_simp
  congr 1
  exact tsum_congr fun _ => by ring

private theorem uvSection_shortWhiteProfile_cosetSum
    (Γ : AddSubgroup Pt) (τ phase : AddChar Pt ℂ) (hτ : ∀ z, ‖τ z‖ = 1)
    (hphase : ∀ z, ‖(phase⁻¹) z‖ = 1) (K row : Pt → ℂ) (hK : Summable (fun z => ‖K z‖))
    (hrow : Summable (fun z => ‖row z‖)) (c : ℂ) (j : Option (Fin 2)) (q : Pt ⧸ Γ) :
    uvKernelCosetSum Γ (uvKernelTwist τ
        (fun z => (if j = none then uvKernelTwist phase⁻¹ K z else 0) - c * row z)) q =
      (if j = none then uvKernelCosetSum Γ (uvKernelTwist (τ * phase⁻¹) K) q else 0) -
        c * uvKernelCosetSum Γ (uvKernelTwist τ row) q := by
  let k (z : Pt) := if j = none then uvKernelTwist (τ * phase⁻¹) K z else 0
  let r := uvKernelTwist τ row
  have hk : Summable (fun z => ‖k z‖) := by
    by_cases hj : j = none
    · simpa only [k, hj, if_true, uvKernelTwist, AddChar.mul_apply, norm_mul, hτ, hphase, one_mul]
        using hK
    · simp [k, hj]
  have hr : Summable (fun z => ‖r z‖) := by simpa only [r, uvKernelTwist, norm_mul, hτ, one_mul] using hrow
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [uvKernelCosetSum_mk, uvKernelCosetSum_mk, uvKernelCosetSum_mk]
  have hterm (γ : Γ) : uvKernelTwist τ
      (fun z => (if j = none then uvKernelTwist phase⁻¹ K z else 0) - c * row z)
      (w + γ.val) = k (w + γ.val) - c * r (w + γ.val) := by
    by_cases hj : j = none <;> simp only [hj, k, r, uvKernelTwist, if_true, if_false, AddChar.mul_apply] <;> ring
  simp_rw [hterm]
  have hi : Function.Injective (fun γ : Γ => w + γ.val) := fun _ _ h =>
    Subtype.ext (add_left_cancel h)
  rw [(hk.comp_injective hi).of_norm.tsum_sub ((hr.comp_injective hi).of_norm.mul_left c),
    tsum_mul_left]
  by_cases hj : j = none <;> simp [k, r, hj]

/-- The actual white receiver at a free slot agrees with the periodized
principal plane profile, including the compensating jet coefficient. -/
theorem uvSection_shortWhiteFreeReceiver_eq_native
    {F : RGAdmissible (ℝ × ℝ)} {W : CoefficientRgCompactLiquidWeightSet}
    {support : ℝ} {s : {x : ℝ // 0 < x}} {b : ℝ}
    {P : VacuumPacketOneMember W support s b} {β : ℝ}
    (d : UVSectionS8PhysicalDatum F P β) (hr : d.receivingRadius ≠ 0) {M : ℝ}
    (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup d.frame.family d.frame.member) (P.O d.i d.y) M)
    {κ sc Ci Cg : ℝ}
    (H : JetKernelTreeShellControl
      (sourceRGShellPairing (P.O d.i d.y) (movingNativeCorrectionSymbol (P.O d.i d.y)))
      κ sc Ci Cg)
    (i : Fin (Fintype.card X[d.T])) (g : Fin 2) (j : Option (Fin 2)) (q : Q[d.T]) (u : ℂ)
    (hu : u * (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹) =
      -(lastModeFourierNormalization d.T * (↑(Fintype.card X[d.T]) : ℂ)⁻¹)) :
    let O := P.O d.i d.y
    let S := sourceFastSetup (P.fast d.i) d.y
    let Γ := torusFirstStepModePeriodLattice d.T
    let owner := torusFirstStepModeCoordinates (uvSectionOwners d.T 0 (rgBerezinCoordinateIndex d.T i))
    let K := (P.K d.i).externalKernel d.y
    let phase := finiteVolumeJetChargeCharacter (jetBlackLabel g) (O.shell.p g)
    let τ := d.G.flavorTwist O g
    let R := uvKernelRes (fun z => -uvSectionReducedKernel S O g z)
    let L := uvSectionPlaneLine O g JetMultiIndex.zero JetMultiIndex.zero
    let row := uvKernelConv (uvKernelTwist phase⁻¹ K) (uvKernelConv R L)
    let c := lastMode_compensatingJetCoefficient S g j
    let profile (z : Pt) :=
      (if j = none then uvKernelTwist phase⁻¹ K z else 0) - c * row z
    Summable (fun z => ‖K z‖) → Summable (fun z => ‖row z‖) →
    u * infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
        (fun x => (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹) *
          ((τ⁻¹) owner * profile (x - owner))) q =
      uvNativeFieldHistoryReceiving d.G d.frame O d.nativeIx (P.cut d.i) d.receivingRadius
        (i, 0) ((jetWhiteLabel g, j.elim JetMultiIndex.zero JetMultiIndex.unit), q) /
        finiteVolumeBBFLegGauge Γ (d.G.flavorTwist O) (jetWhiteLabel g) q := by
  intro O S Γ owner K phase τ R L row c profile hK hrow
  have howner : (owner : Q[d.T]) = torusFirstStepModeQuotientEquiv d.T (rgBerezinCoordinateIndex d.T i) := by
    rw [← torusFirstStepModeQuotientEquiv_mk]
    apply congrArg (torusFirstStepModeQuotientEquiv d.T)
    exact physicalT3_uvMatchedSiteLift_project d.T 0 _
  let x := infraredTorusImageEquiv Γ (q, 0)
  have hτ := finiteVolumeBBFFlavorTwist_norm_eq_one O.shell.p
    (torusFirstStepOrientationCharacter d.G.twist)⁻¹
    (fun z => torusFirstStepOrientationCharacter_norm d.G.twist (-z)) g
  have hne : τ x ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖τ x‖ = 1 from hτ x]; norm_num)
  have hg : finiteVolumeBBFLegGauge Γ (d.G.flavorTwist O) (jetWhiteLabel g) q =
      τ x := by
    fin_cases g <;> rfl
  have htwist : τ * phase⁻¹ = (torusFirstStepOrientationCharacter d.G.twist)⁻¹ := by
    change (phase * (torusFirstStepOrientationCharacter d.G.twist)⁻¹) * phase⁻¹ = _
    rw [mul_comm phase _, mul_assoc, mul_inv_cancel, mul_one]
  have hFree := uvSection_shortWhiteFreeReceiver_periodization Γ τ profile owner q
  change infraredTwistedPeriodization Γ (τ.compAddMonoidHom Γ.subtype)
      (fun z => (τ⁻¹) owner * profile (z - owner)) q / (τ⁻¹) x = _ at hFree
  have hphase (z : Pt) : ‖(phase⁻¹) z‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  rw [uvSection_shortWhiteProfile_cosetSum Γ τ phase hτ hphase K row hK hrow c j,
    htwist] at hFree
  rw [uvSection_shortNativeWhiteReceiver_eq_periodized d hr hM H,
    uvSection_shortReceiver_setup_eq, hg, ← howner, ← hu]
  rw [uvSection_shortActualExternal_eq_cosetSum d]
  rw [← hFree]
  unfold infraredTwistedPeriodization
  simp_rw [mul_left_comm _ (torusFirstStepModeGauge d.G.twist * (Real.sqrt P.C.scale : ℂ)⁻¹),
    tsum_mul_left, AddChar.inv_apply']
  field_simp
  all_goals congr 1 <;> exact tsum_congr fun _ => by ring

/-- The actual native receiver vanishes for letters outside its supported
colour and derivative orders. -/
theorem uvSection_shortNativeReceiver_eq_zero_of_unsupported
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {M : ℝ} (hM : VacuumPlanarMemberInverseReserves (sourceFastSetup S.family S.member) O M)
    {κ s Ci Cg : ℝ}
    (H : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Ci Cg)
    {m : ℕ} (ix : Fin m ≃ JetLeg × Q[T]) (cut : TorusFirstStepCutoff) {r : ℝ} (hr : r ≠ 0)
    (i : Fin (Fintype.card X[T])) (c : Fin 2) (a : JetLeg) (q : Q[T])
    (ha : if c = 0 then ∀ f : Fin 2, ∀ j : Option (Fin 2),
        a ≠ (jetWhiteLabel f, j.elim JetMultiIndex.zero JetMultiIndex.unit)
      else ∀ f : Fin 2, a ≠ (jetBlackLabel f, JetMultiIndex.zero)) :
    uvNativeFieldHistoryReceiving G S O ix cut r (i, c) (a, q) = 0 := by
  classical
  rw [uvNativeFieldHistoryReceiving_eq_outerReceive]
  unfold uvFieldNativeSection_outerReceive
  apply Finset.sum_eq_zero
  intro j _
  dsimp only
  rw [uvSection_shortNativeLift_mul_siteUnit cut G.twist hr]
  by_cases hb : (G.sites j).2 = true
  · by_cases hc : c = 0
    · have hne (x : Q[T]) (f : Fin 2) (u : Option (Fin 2)) :
          ix.symm (a, q) ≠ ix.symm ((jetWhiteLabel f, u.elim JetMultiIndex.zero JetMultiIndex.unit), x) := by
        intro he
        exact (if_pos hc ▸ ha) f u (congrArg Prod.fst (ix.symm.injective he))
      have hw (f : Fin 2) : (jetWhiteLabel f).val % 2 ≠ 0 := by fin_cases f <;> decide
      simp only [hb, hc, ite_true, uvFieldNativeSection_receive, hw, ite_false,
        ← Matrix.transpose_nonsing_inv, Matrix.transpose_apply]
      apply mul_eq_zero.mpr
      right
      apply Finset.sum_eq_zero
      intro w _
      rw [(uvTorus_whiteReceive G S O hM H ix).2 _ _ hne]
      exact if_neg (hne _ w none)
    · simp [hb, hc]
  · have hb' : (G.sites j).2 = false := Bool.eq_false_iff.mpr hb
    by_cases hc : c = 0
    · simp [hb', hc]
    · have hne (f : Fin 2) (x : Q[T]) :
          ix.symm (a, q) ≠ ix.symm ((jetBlackLabel f, JetMultiIndex.zero), x) := by
        intro he
        exact (if_neg hc ▸ ha) f (congrArg Prod.fst (ix.symm.injective he))
      have hBlack (f : Fin 2) : (jetBlackLabel f).val % 2 = 0 := by fin_cases f <;> decide
      simp only [hb', hc, ite_false, Bool.false_eq_true, uvFieldNativeSection_receive,
        hBlack, ite_true]
      apply mul_eq_zero.mpr
      right
      exact Finset.sum_eq_zero fun w _ => (uvTorus_blackReceive G S O hM H ix).2 w _ _ hne

end TiltedIsing.Impl.RG.Packet3

