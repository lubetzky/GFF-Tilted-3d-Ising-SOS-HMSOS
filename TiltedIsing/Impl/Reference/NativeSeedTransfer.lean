-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
public import TiltedIsing.Impl.Reference.NativeTransferRepresentation
import TiltedIsing.Impl.Reference.NativeRemainderRepresentation
import TiltedIsing.Impl.Reference.ReceivingParity
public import TiltedIsing.Impl.Reference.PositionTorusRunGuards
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import TiltedIsing.Impl.Reference.SelectedCenteredKinetic
public import TiltedIsing.Impl.Reference.PositionPlaneComparison
import TiltedIsing.Impl.Reference.PositionShellDifferenceAssembly
import Mathlib.Tactic

/-! # The trimmed seed family without the transfer hypothesis

`selectedPositionTorusSeedTrim_mass_le` takes as a hypothesis that the marked rows of the
native torus shell on the seed labels represent `T_t unit_t`. Here that hypothesis is
discharged by `selectedPositionTorusShellRows_succ_transferReads`: its marked input is the
seed atom, which is the source unit itself (`nativeSeedWords_markedWord_eq`), even and
invariant under the retained translations; its ordinary inputs are those of the ordinary
sector; and the outgoing marked rows have finite mass by the bound on the rows other than the
`(w,w)` contact row (`selectedPositionTorusAtomSector_otherRows_mass_le_of_activity`) and the
finite mass of that contact row, which is a pair atom. -/

public section

open MeasureTheory Filter
open scoped ENNReal BigOperators Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Splitting one label off an `ℝ≥0∞`-valued series over a subtype. -/
theorem tsum_eq_add_tsum_subtype_ne_of_ennreal {ι : Type*} (f : ι → ℝ≥0∞) (l₀ : ι) :
    ∑' l, f l = f l₀ + ∑' l : {l // l ≠ l₀}, f l := by
  classical
  rw [ENNReal.tsum_eq_add_tsum_ite l₀]
  congr 1
  rw [show (∑' l : {l // l ≠ l₀}, f l) = ∑' l : ({l | l ≠ l₀} : Set ι), f l from rfl,
    tsum_subtype]
  refine tsum_congr fun l => ?_
  by_cases h : l = l₀ <;> simp [h]

open Classical in
/-- **The trimmed seed family from the ordinary inputs (item (i)).** For the seed labels (an
ordinary sector `U₀` and one `(w,w)` pair atom carrying the unit amplitude of scale `t`), on
a coupling disc, if the ordinary words represent the ordinary shell input `X` at scale `t`
(with absolutely summable coordinates) and the run guards of the transfer step hold, then there
is an amplitude `γ` such that the marked rows of the native torus shell other than the `(w,w)`
contact row, together with one `(w,w)` pair atom of amplitude `γ`, represent `R_t unit_t`, and
this trimmed family has mass at most `3 (64 C₁ + 40 C₂ W) θ B E`, where
`B = A²/((c/2)·sqrtDisc)` and `E` is the ordinary activity of `U₀`. This is
`selectedPositionTorusSeedTrim_mass_le` with its transfer hypothesis discharged by
`selectedPositionTorusShellRows_succ_transferReads`. -/
theorem selectedPositionTorusSeedTrim_of_ordinaryReads
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j : ℕ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^j)⁻¹
        let T (L : ℝ) := (packet7InitialRadius D/2)*L
        ‖nativeStepRatio D g j‖ ≤ 1/2 → nativeDivisor D g j ≠ 0 →
        nativeDivisor D g (j+1) ≠ 0 →
        ∀ {L : ℝ}, 0 < L →
        ∀ [Fact (0 < T L)] [Fact (0 < R*T L)] [Fact (0 < (R/2)*T L)],
        1 < R * T L → ((0 : ℤ), (0 : ℤ)) ∈ irModes c L →
        planeNorm (adaptedMode L (0, 0)) ≤ c / 2^(j+1) → Real.pi / T L ≤ R/2 →
        ∀ (κ : ℝ), 0 < κ → κ ≤ κ₀ →
        ∀ {I : Fin 2 → Type} (ord : NativePositionWordLabels I)
          (U₀ : ∀ i : I 0, VectorMeasure ((Fin (ord.degree 0 i) ⊕ Fin 0) → ℝ × ℝ) ℂ),
          (∀ l k, (ord.directions 0 l k).length ≤ 2) →
        ∀ (ρ a₀ A : ℝ), 0 < ρ → ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A →
        0 < a₀ → 0 < A → a₀ + A/4 ≤ A → Γ ≤ (A/4)^2 → a₀ + 4 * Real.sqrt Γ ≤ A →
        (∀ l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
          ∂(U₀ l).variation) < ⊤) →
        let labels := nativeSeedLabels ord (decide (w = 1))
        let U := nativeSeedWords ord (decide (w = 1)) U₀ (nativeSourceUnitAtomAmplitude D g j)
        let d (a : Fin 2) := if a = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
        let e (n : Fin 2) (l : nativeSeedIndex (I 0) n) :=
          ENNReal.ofReal (A^(labels.degree n l) * (Real.sqrt R)^(labels.degree n l) *
            R^(ordinaryJetOrder (labels.directions n l) + n.val) / R^2) *
          ∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
            ∂((d n ^ (labels.degree n l/2)) • U n l).variation
        ENNReal.ofReal θ * (∑' l, e 0 l) ≤ 1/2 → (∑' l, e 0 l) < ⊤ →
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let V := gmt20NativePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g
        let X := gmt20NativeShellInput (packet7C3Parameters D) c L (nativeStepRatio D g j) (V j L)
        let Q := nativeReceivingLowModeProjection c L j
        let bas := basis (irDim c L)
        let Y := fun i : I 0 => nativeSuccessorPairedJetWord c L (T L) a
          (ord.colors 0 i) (ord.directions 0 i) (U₀ i)
        1 ≤ T L →
        (∀ᶠ N : ℤ in Filter.atTop, scalarPart (gmt20NativeUVWeight (packet7C3Parameters D)
          packet7C3UVProfile c packet7Gaussian g L N) ≠ 0) →
        (∀ k < j, nativeReceivingVacuum D g L k ≠ 0) →
        Summable (fun n => ‖scalarPart (stepLogCoefficient (nativeReceivingCovariance D g L j)
          (substitute X) n)‖) →
        (∀ v, Summable fun i => ‖bas.coord v (Q (Y i))‖) →
        (∀ v, HasSum (fun i => bas.coord v (Q (Y i))) (bas.coord v (Q X))) →
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows := nativePositionShellRowsT_withContacts labels D g j L U
        let l₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
        let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeJetMass (T L) κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
        let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeSuccessorPairedJetWord c L (T L) a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
        let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L (T L) a
          (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
          (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
        let Q' := nativeReceivingLowModeProjection c L (j+1)
        let x := nativeSourceUnit D g w L j
        let C₁ := ENNReal.ofReal (nativePositionTorusTrimCost κ)
        let a₁ := ρ * Real.sqrt (1/2)
        let C₂ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
          ENNReal.ofReal ((min ((a₁ * Real.sqrt R)^2) ((a₁ * Real.sqrt R)^4) * min 1 R)⁻¹) *
          ENNReal.ofReal (R^2/R)
        let wt (l : NativePositionLocalLabel 1) :=
          ENNReal.ofReal (ρ^(nativePositionLocalWordLabels.degree 1 l) *
            (Real.sqrt (R/2))^(nativePositionLocalWordLabels.degree 1 l) *
            (R/2)^(ordinaryJetOrder (nativePositionLocalWordLabels.directions 1 l) +
              (1 : Fin 2).val) / (R/2)^2)
        ∃ γ : ℂ,
          (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
            HasSum (Sum.elim
                (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
                  l ≠ .contact l₀} => read (word l))
                (fun _ : Unit => read (atom γ)))
              (read (Q' (nativeReceivingRemainder D g w L j x)))) ∧
          (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
              l ≠ .contact l₀}, mass l) +
              nativeJetMass (m := 1) (T L) κ ρ (R/2) (R/2) (fun _ : Fin 2 => [])
                (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤
            3 * ((64 * C₁ + 40 * C₂ * ∑' l, wt l) * ENNReal.ofReal θ *
              ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) *
              (∑' l, e 0 l)) := by
  obtain ⟨θ₁, Γ₁, κ₁, hθ₁, hΓ₁, hκ₁, h36⟩ :=
    selectedPositionTorusAtomSector_otherRows_mass_le_of_activity P
  obtain ⟨θ₂, Γ₂, κ₂, δ, hθ₂, hΓ₂, hκ₂, hδ, hTr⟩ := selectedPositionTorusShellRows_succ_transferReads P
  refine ⟨max θ₁ θ₂, max Γ₁ Γ₂, min κ₁ κ₂, δ, lt_max_of_lt_left hθ₁, le_max_of_le_left hΓ₁,
    lt_min hκ₁ hκ₂, hδ, ?_⟩
  intro i g w j hg D c R T hz hdiv hdiv' L hL _ _ _ hRT hn hmesh hπ κ hκ hcap I ord U₀ hDirs
    ρ a₀ A hρ hRes ha₀ hA hRes4 hGram hRes' hWin0 labels U d e hsmall hOrd a V X Q bas Y hT1 hUV
    hVac hLog hYs hY new rows l₀ mass word atom Q' x C₁ a₁ C₂ wt
  have hR : 0 < R := by positivity
  have hΓ1 : Real.sqrt Γ₁ ≤ Real.sqrt (max Γ₁ Γ₂) := Real.sqrt_le_sqrt (le_max_left _ _)
  have hΓ2 : Real.sqrt Γ₂ ≤ Real.sqrt (max Γ₁ Γ₂) := Real.sqrt_le_sqrt (le_max_right _ _)
  have hθ1 : ENNReal.ofReal θ₁ ≤ ENNReal.ofReal (max θ₁ θ₂) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  have hθ2 : ENNReal.ofReal θ₂ ≤ ENNReal.ofReal (max θ₁ θ₂) :=
    ENNReal.ofReal_le_ofReal (le_max_right _ _)
  have hB : (∑' h, e 1 h) =
      ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) := by
    rw [show (∑' h, e 1 h) = e 1 PUnit.unit from (hasSum_unique (fun h : PUnit => e 1 h)).tsum_eq]
    exact nativeSourceUnitAtom_activity D g j hdiv (T L) κ A R hR
  have hWin : ∀ n l, (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
      ∂(U n l).variation) < ⊤ := by
    intro n l
    fin_cases n
    · exact hWin0 l
    · change (∫⁻ x, referenceUV_torusSteinerWeight (R*T L) κ (fun l => R • x l)
        ∂(VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ)
          (nativeSourceUnitAtomAmplitude D g j)).variation) < ⊤
      rw [lintegral_torusSteinerWeight_dirac_zero ⟨.inr 0⟩]
      exact enorm_lt_top
  have hsmall₁ : ENNReal.ofReal θ₁ * (∑' l, e 0 l) ≤ 1/2 :=
    (mul_le_mul' hθ1 le_rfl).trans hsmall
  have hsmall₂ : ENNReal.ofReal θ₂ * (∑' l, e 0 l) ≤ 1/2 :=
    (mul_le_mul' hθ2 le_rfl).trans hsmall
  -- the rows other than the `(w,w)` contact row
  have hOther := h36 i g j hz hL hRT κ hκ (hcap.trans (min_le_left _ _)) labels U
    (nativeSeedLabels_directions_length_le ord _ hDirs) (fun _ => rfl)
    (nativeSeedLabels_not_irrelevant ord _) (fun _ => nativeSourceUnitAtomAmplitude D g j)
    (fun _ => rfl) l₀
    (fun h l hl => nativeSeedLabels_carryContact_eq_zero ord _ h _ _ _ l hl) ρ A hρ
    (by linarith) hWin hsmall₁ hOrd (by rw [hB]; exact ENNReal.ofReal_lt_top)
  rw [hB] at hOther
  have hW : (∑' l : NativePositionLocalLabel 1, wt l) ≠ ⊤ := by
    rw [tsum_fintype]
    exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  have hM : ∀ θ' : ℝ, (64 * C₁ + 40 * C₂ * ∑' l, wt l) * ENNReal.ofReal θ' *
      ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) * (∑' l, e 0 l) < ⊤ := by
    intro θ'
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top) hOrd
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top, ?_⟩
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ?_) hW.lt_top
    refine ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) ?_)
      ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    exact ENNReal.add_lt_top.mpr ⟨by simp, ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  have hOther' : (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
      l ≠ .contact l₀}, mass l) < ⊤ := by
    rw [nativePositionShellLabel_tsum_ne_contact labels 1 l₀ mass]
    exact hOther.trans_lt (hM θ₁)
  -- the `(w,w)` contact row is a pair atom, of finite mass
  obtain ⟨α, h0⟩ : ∃ α : ℂ, rows 1 (.contact l₀) =
      VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) α := ⟨_, rfl⟩
  have hContact : mass (.contact l₀) < ⊤ := by
    change nativeJetMass (m := 1) (T L) κ ρ (R/2) (R/2) (fun _ : Fin 2 => [])
      (rows 1 (.contact l₀)) < ⊤
    rw [h0, nativeJetMass_markedPairAtom (T L) κ ρ (R/2) (R/2) (half_pos hR) α]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top enorm_lt_top
  have hOut : nativeJetFamilyMass (new.degree 1) (T L) κ ρ (R/2) (R/2) (new.directions 1)
      (rows 1) < ⊤ := by
    change (∑' l, mass l) < ⊤
    rw [tsum_eq_add_tsum_subtype_ne_of_ennreal mass (.contact l₀)]
    exact ENNReal.add_lt_top.mpr ⟨hContact, hOther'⟩
  -- the transfer representation of the marked rows
  have hE : ∀ n, (∑' l, e n l) < ⊤ := by
    intro n
    fin_cases n
    · exact hOrd
    · change (∑' h, e 1 h) < ⊤
      rw [hB]
      exact ENNReal.ofReal_lt_top
  have hZ (h : nativeSeedIndex (I 0) 1) :
      nativeSuccessorPairedJetWord c L (c/2*L) a (labels.colors 1 h) (labels.directions 1 h)
        (U 1 h) = x :=
    nativeSeedWords_markedWord_eq ord U₀ D g w hL j h
  have hZsum : ∀ v, HasSum (fun h : nativeSeedIndex (I 0) 1 => bas.coord v (Q
      (nativeSuccessorPairedJetWord c L (c/2*L) a (labels.colors 1 h) (labels.directions 1 h)
        (U 1 h)))) (bas.coord v (Q x)) := by
    intro v
    simp only [hZ]
    have : Unique (nativeSeedIndex (I 0) 1) := inferInstanceAs (Unique PUnit)
    exact hasSum_unique _
  have hrep := hTr i g j hg hz hL κ hκ (hcap.trans (min_le_right _ _)) labels U a₀ A ha₀ hA hRes4
    ((le_max_right _ _).trans hGram) (by linarith) (nativeSeedLabels_directions_length_le ord _ hDirs)
    hWin hE hsmall₂ ρ hρ hOut x (parityMap_nativeSourceUnit D g w L j)
    (fun z => nativeOrdinaryTranslate_nativeSourceUnit D g w L j _ z) hT1 hUV hVac hLog hYs hY
    (fun v => by
      change Summable fun h : PUnit => _
      exact Summable.of_finite)
    hZsum
  have hrep' : ∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
      HasSum (fun l => read (word l)) (read (Q' (nativeReceivingTransfer D g L j x))) := hrep
  obtain ⟨γ, hγ, hmass⟩ := nativePositionShellSeedTrim_of_transferReads D g w hL j hn hmesh hdiv'
    hπ labels U κ ρ hκ.le hρ x _ (hM θ₁) hOther hrep'
  refine ⟨γ, hγ, hmass.trans ?_⟩
  gcongr

/-- At a step ratio of modulus at most `1/2` the native divisor `1 + z` is nonzero. -/
theorem nativeDivisor_ne_zero_of_stepRatio_le (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (h : ‖nativeStepRatio D g j‖ ≤ 1/2) : nativeDivisor D g j ≠ 0 := by
  intro h0
  have h1 : nativeStepRatio D g j = -1 := by
    have : nativeDivisor D g j = 1 + nativeStepRatio D g j := rfl
    rw [this] at h0
    linear_combination h0
  rw [h1] at h
  norm_num at h

/-- **The period guards of the seed step hold eventually.** At each fixed depth `p`, for every
sufficiently large period: `1 < R·T`, the zero mode is retained, the zero mode lies in the
outgoing shell at depth `p + 1`, and `π/T ≤ R/2` (`R = 2^{-p}`, `T = (c/2) L`). -/
theorem eventually_nativeSeedTrim_periodGuards (D : AdaptedInfraredCutoffData) (p : ℕ) :
    let c := packet7InitialRadius D
    let R := ((2 : ℝ)^p)⁻¹
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ 1 < R * (c/2*L) ∧ ((0 : ℤ), (0 : ℤ)) ∈ irModes c L ∧
      planeNorm (adaptedMode L (0, 0)) ≤ c / 2^(p+1) ∧ Real.pi / (c/2*L) ≤ R/2 := by
  intro c R
  have hc2 : 0 < c/2 := (packet7C3_selectedTopCarrier D).1
  have hc : 0 < c := by linarith
  have hR : 0 < R := by positivity
  have hT : Tendsto (fun L : ℝ => R * (c/2*L)) atTop atTop :=
    Tendsto.const_mul_atTop hR (Tendsto.const_mul_atTop hc2 tendsto_id)
  filter_upwards [eventually_gt_atTop 0, hT.eventually_gt_atTop 1,
    hT.eventually_ge_atTop (2*Real.pi), eventually_selectedProbe_in_lowShell D (p+1)]
    with L hL h1 h2 hmesh
  have hTpos : 0 < c/2*L := by positivity
  refine ⟨hL, h1, ?_, hmesh, ?_⟩
  · have hlt : planeNorm (adaptedMode L (0, 0)) < c := by
      refine hmesh.trans_lt (div_lt_self hc ?_)
      exact one_lt_pow₀ (by norm_num) (by omega)
    have h0 : (0 : ℤ) ≤ ⌈c * L / (2 * Real.pi)⌉ := Int.ceil_nonneg (by positivity)
    simp only [irModes, irBoxRadius, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hlt⟩
  · rw [div_le_iff₀ hTpos]
    have : R/2 * (c/2*L) = R * (c/2*L) / 2 := by ring
    linarith

open Classical in
/-- **The trimmed seed family on the ordinary torus track (item (i), with every guard
discharged).** Let the native torus track from a seed at physical depth `j₀` have, at step
`k` (physical depth `p = j₀ + k`), the receiving rows of the native targets and the bounds
`NativePositionTorusTrackBoundsAt`, and let the step ratio at depth `p + 1` have modulus at
most `1/2`. Then for every sufficiently large period there are an activity parameter `κ`,
weights `a₀, A` and an amplitude `γ` such that the marked rows of the native torus shell on the
seed labels (the ordinary track at step `k` and one `(w,w)` pair atom with the unit amplitude
of scale `p`) other than the `(w,w)` contact row, together with one `(w,w)` pair atom of
amplitude `γ`, represent `R_p unit_p`, and this trimmed family has mass at weight `√2 a₀` at
most `3 (64 C₁ + 40 C₂ W) θ B E`, `B = A²/((c/2)·sqrtDisc)` and `E` the ordinary activity of the
track at step `k`. -/
theorem selectedPositionTorusTrackSeedTrim_eventually
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
        (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : ℝ → NativePositionWords base.2) (k : ℕ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let p := j₀ + k
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^p)⁻¹
        let ord := (nativePositionTrackLabels base k).2
        let track := nativePositionTorusTrack base D g j₀ seed k
        (∀ m l k, (base.2.directions m l k).length ≤ 2) →
        Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
          (nativePositionTorusTrackTarget D g w j₀) k track →
        NativePositionTorusTrackBoundsAt base D g θ Γ κ₀ j₀ k track →
        ‖nativeStepRatio D g (p+1)‖ ≤ 1/2 →
        ∀ᶠ L : ℝ in atTop,
        ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
        let T := c/2*L
        ∃ κ a₀ A : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 0 < a₀ ∧ a₀ + 4 * Real.sqrt Γ ≤ A ∧
        let ρ := Real.sqrt 2 * a₀
        let labels := nativeSeedLabels ord (decide (w = 1))
        let U := nativeSeedWords ord (decide (w = 1)) (track L 0)
          (nativeSourceUnitAtomAmplitude D g p)
        let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g p)⁻¹
        let E := ∑' l, nativeJetMass T κ A R R (ord.directions 0 l)
          (d 0 ^ (ord.degree 0 l/2) • track L 0 l)
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows := nativePositionShellRowsT_withContacts labels D g p L U
        let l₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
        let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
        let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
        let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L T a
          (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
          (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
        let Q' := nativeReceivingLowModeProjection c L (p+1)
        let x := nativeSourceUnit D g w L p
        let C₁ := ENNReal.ofReal (nativePositionTorusTrimCost κ)
        let a₁ := ρ * Real.sqrt (1/2)
        let C₂ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
          ENNReal.ofReal ((min ((a₁ * Real.sqrt R)^2) ((a₁ * Real.sqrt R)^4) * min 1 R)⁻¹) *
          ENNReal.ofReal (R^2/R)
        let wt (l : NativePositionLocalLabel 1) :=
          ENNReal.ofReal (ρ^(nativePositionLocalWordLabels.degree 1 l) *
            (Real.sqrt (R/2))^(nativePositionLocalWordLabels.degree 1 l) *
            (R/2)^(ordinaryJetOrder (nativePositionLocalWordLabels.directions 1 l) +
              (1 : Fin 2).val) / (R/2)^2)
        ENNReal.ofReal θ * E ≤ 1/2 ∧ E < ⊤ ∧
        ∃ γ : ℂ,
          (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
            HasSum (Sum.elim
                (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
                  l ≠ .contact l₀} => read (word l))
                (fun _ : Unit => read (atom γ)))
              (read (Q' (nativeReceivingRemainder D g w L p x)))) ∧
          (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
              l ≠ .contact l₀}, mass l) +
              nativeJetMass (m := 1) T κ ρ (R/2) (R/2) (fun _ : Fin 2 => [])
                (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤
            3 * ((64 * C₁ + 40 * C₂ * ∑' l, wt l) * ENNReal.ofReal θ *
              ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) * E) := by
  obtain ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, HA⟩ := selectedPositionTorusSeedTrim_of_ordinaryReads P
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g w j₀ base seed k hg D p c R ord track hBase hRows hBd hz'
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  obtain ⟨hz, hEv⟩ := hBd
  have hdiv := nativeDivisor_ne_zero_of_stepRatio_le D g p hz
  have hdiv' := nativeDivisor_ne_zero_of_stepRatio_le D g (p+1) hz'
  filter_upwards [hEv, hRows, eventually_nativeSeedTrim_periodGuards D p] with L hBdL hRowsL hPer
  obtain ⟨-, hBdL⟩ := hBdL
  obtain ⟨hL, hRT, hn, hmesh, hπ⟩ := hPer
  intro i1 i2 i3 T
  obtain ⟨hT1, hUV, hVac, hLog, κ, a₀, A, ρ₀, ρ', hκ, hκc, ha₀, hA, hRes, hGram, hRes', -, hρ',
    hSpatial, hPrice, hSmall, hInc, -⟩ := @hBdL i1 i2 i3
  have hR : 0 < R := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt (1/2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hρ : 0 < Real.sqrt 2 * a₀ := by positivity
  have hResρ : Real.sqrt 2 * a₀ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A := by
    rw [show Real.sqrt 2 * a₀ * Real.sqrt (1/2) = a₀ * (Real.sqrt 2 * Real.sqrt (1/2)) by ring,
      hs2, mul_one]
    exact hRes'
  have hYs (v : Finset (Fin (4*irDim c L))) :=
    summable_maskedCoord_of_mass (ord.degree 0) (ord.positive 0) c L T κ ρ' R p hκ.le hρ' hR
      (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      (ord.colors 0) (ord.directions 0) (hDirs k 0) (track L 0) (hInc 0) v
  have hY (v : Finset (Fin (4*irDim c L))) :=
    hasSum_maskedCoord_of_maskedReads c L p
      (nativePositionTorusTrackRow base D k L i1.out 0 (track L))
      (nativePositionTorusTrackTarget D g w j₀ k L 0) (hRowsL i1.out 0) v
  have hVac' : ∀ k' < p, nativeReceivingVacuum D g L k' ≠ 0 := fun k' hk' => hVac k' (by omega)
  refine ⟨κ, a₀, A, hκ, hκc, ha₀, hRes', hSmall, hPrice 0, ?_⟩
  refine HA i g w p hg hz hdiv hdiv' hL hRT hn hmesh hπ κ hκ hκc ord (track L 0) (hDirs k 0)
    (Real.sqrt 2 * a₀) a₀ A hρ hResρ ha₀ hA hRes hGram hRes' (fun l => hSpatial 0 l)
    hSmall (hPrice 0) hT1 hUV hVac' hLog hYs ?_
  intro v
  exact hY v

/-- Finite family mass gives a finite spatial integral for every word. -/
theorem lintegral_torusSteinerWeight_lt_top_of_familyMass {I : Type*} {m : ℕ} (f : I → ℕ)
    (T κ ρ R : ℝ) [Fact (0 < R*T)] (hρ : 0 < ρ) (hR : 0 < R)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hMass : nativeJetFamilyMass f T κ ρ R R dirs U < ⊤) (l : I) :
    (∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (fun i => R • x i) ∂(U l).variation) < ⊤ := by
  have hRow := (ENNReal.le_tsum (f := fun n => nativeJetMass T κ ρ R R (dirs n) (U n)) l).trans_lt
    hMass
  have hp : ENNReal.ofReal (ρ^(f l) * (Real.sqrt R)^(f l) * R^(ordinaryJetOrder (dirs l) + m) /
      R^2) ≠ 0 := by positivity
  unfold nativeJetMass at hRow
  exact lt_top_iff_ne_top.mpr fun h => by
    rw [h, ENNReal.mul_top hp] at hRow
    exact lt_irrefl _ hRow

/-- **The torus ordinary mass is eventually below any strict bound of the plane mass.** If
torus families converge to a plane family in the comparison mass and the plane mass is below
`M`, then the torus mass is eventually at most `M`. -/
theorem nativeJetFamilyMassAt_eventually_le_of_plane {I : Type*} {m : ℕ} (f : I → ℕ)
    (hf : ∀ l, 0 < f l) (dirs : ∀ l, Fin (f l) → List (Fin 2)) (T : ℝ → ℝ) (κ ρ R : ℝ)
    (hκ : 0 ≤ κ) (U : ℝ → ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (P : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ) (M : ℝ≥0∞)
    (hP : nativeJetPlaneFamilyMass f κ ρ R R dirs P < M)
    (hCmp : Tendsto (fun L => nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L - P)) atTop (𝓝 0)) :
    ∀ᶠ L in atTop, nativeJetFamilyMassAt f (T L) κ ρ R R dirs (U L) ≤ M := by
  obtain ⟨r, hr, hlt⟩ := ENNReal.lt_iff_exists_add_pos_lt.mp hP
  filter_upwards [hCmp.eventually (gt_mem_nhds (by exact_mod_cast hr : (0 : ℝ≥0∞) < r))]
    with L hL
  have hSlots (l : I) : Nonempty (Fin (f l) ⊕ Fin m) := ⟨.inl ⟨0, hf l⟩⟩
  have hPl := nativeJetFamilyMassAt_le_plane f hSlots (T L) κ ρ R R hκ dirs P
  unfold nativeJetFamilyMassAt at hL hPl ⊢
  split
  · rename_i h
    have : Fact (0 < R * T L) := ⟨h⟩
    rw [dite_eq_left h] at hL hPl
    have hTri := nativeJetFamilyMass_sub_le f (T L) κ ρ R R dirs (U L) P 0
    simp only [Pi.zero_apply, sub_zero] at hTri
    refine hTri.trans (le_trans ?_ hlt.le)
    rw [add_comm]
    exact add_le_add hPl hL.le
  · exact zero_le

open Classical in
/-- **The trimmed seed family on the ordinary torus track, sized by the plane (items (i)
and (β)).** Let the native torus track from a seed at physical depth `j₀` have at step `k`
(physical depth `p = j₀ + k`) the receiving rows of the native targets and the run guards of
`NativePositionTorusTrackBoundsAt` (at any constants), let the step ratio at depth `p + 1` have
modulus at most `1/2`, and let the ordinary sector of the track converge in the comparison
mass at weight `ρ ≥ 20√Γ` to a plane family of plane mass `< M`, with `θ M ≤ 1/2`. Then for
every sufficiently large period, with `A = (24/25) ρ`, there is an amplitude `γ` such that the
marked rows of the native torus shell on the seed labels other than the `(w,w)` contact row,
together with one `(w,w)` pair atom of amplitude `γ`, represent `R_p unit_p`, and this trimmed
family has mass at weight `√2·A/2` at most `3 (64 C₁ + 40 C₂ W) θ B M`,
`B = A²/((c/2)·sqrtDisc)`. With the plane bound `M = O(‖g‖)` of the ordinary plane track this
is the bound `O(‖g‖)` on the trimmed seed. -/
theorem selectedPositionTorusTrackSeedTrim_of_planeComparison
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ δ : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < δ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (j₀ : ℕ)
        (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
        (seed : ℝ → NativePositionWords base.2) (k : ℕ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        let p := j₀ + k
        let c := packet7InitialRadius D
        let R := ((2 : ℝ)^p)⁻¹
        let ord := (nativePositionTrackLabels base k).2
        let track := nativePositionTorusTrack base D g j₀ seed k
        (∀ m l k, (base.2.directions m l k).length ≤ 2) →
        Packet7R1LatticeReceivingRows D (fun j => j₀ + j) (nativePositionTorusTrackRow base D)
          (nativePositionTorusTrackTarget D g w j₀) k track →
        ∀ θ' Γ' κ' : ℝ, NativePositionTorusTrackBoundsAt base D g θ' Γ' κ' j₀ k track →
        ‖nativeStepRatio D g (p+1)‖ ≤ 1/2 →
        ∀ (κ ρp : ℝ) (M : ℝ≥0∞), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρp →
        ENNReal.ofReal θ * M ≤ 1/2 →
        ∀ P₀ : ∀ l : (nativePositionTrackLabels base k).1 0,
          VectorMeasure ((Fin (ord.degree 0 l) ⊕ Fin (0 : Fin 2).val) → ℝ × ℝ) ℂ,
        nativeJetPlaneFamilyMass (ord.degree 0) κ ρp R R (ord.directions 0) P₀ < M →
        Tendsto (fun L => nativeJetFamilyMassAt (ord.degree 0) (c/2*L) κ ρp R R (ord.directions 0)
          (track L 0 - P₀)) atTop (𝓝 0) →
        ∀ᶠ L : ℝ in atTop,
        ∀ [Fact (0 < c/2*L)] [Fact (0 < R*(c/2*L))] [Fact (0 < (R/2)*(c/2*L))],
        let T := c/2*L
        let A := (24/25 : ℝ) * ρp
        let ρ := Real.sqrt 2 * (A/2)
        let labels := nativeSeedLabels ord (decide (w = 1))
        let U := nativeSeedWords ord (decide (w = 1)) (track L 0)
          (nativeSourceUnitAtomAmplitude D g p)
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        let new := nativePositionShellWordLabels labels nativePositionLocalWordLabels
        let rows := nativePositionShellRowsT_withContacts labels D g p L U
        let l₀ : NativePositionLocalLabel 1 := nativePositionLocalPairColors (decide (w = 1))
        let mass (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeJetMass T κ ρ (R/2) (R/2) (new.directions 1 l) (rows 1 l)
        let word (l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1) :=
          nativeSuccessorPairedJetWord c L T a (new.colors 1 l) (new.directions 1 l) (rows 1 l)
        let atom (γ : ℂ) := nativeSuccessorPairedJetWord c L T a
          (nativePositionLocalPairColors (decide (w = 1))) (fun _ => [])
          (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ)
        let Q' := nativeReceivingLowModeProjection c L (p+1)
        let x := nativeSourceUnit D g w L p
        let C₁ := ENNReal.ofReal (nativePositionTorusTrimCost κ)
        let a₁ := ρ * Real.sqrt (1/2)
        let C₂ := 24 * (1 + 2 * ENNReal.ofReal (1/R)) *
          ENNReal.ofReal ((min ((a₁ * Real.sqrt R)^2) ((a₁ * Real.sqrt R)^4) * min 1 R)⁻¹) *
          ENNReal.ofReal (R^2/R)
        let wt (l : NativePositionLocalLabel 1) :=
          ENNReal.ofReal (ρ^(nativePositionLocalWordLabels.degree 1 l) *
            (Real.sqrt (R/2))^(nativePositionLocalWordLabels.degree 1 l) *
            (R/2)^(ordinaryJetOrder (nativePositionLocalWordLabels.directions 1 l) +
              (1 : Fin 2).val) / (R/2)^2)
        ∃ γ : ℂ,
          (∀ read : Alg (irDim c L) →ₗ[ℂ] ℂ, (∀ Z, read (Q' Z) = read Z) →
            HasSum (Sum.elim
                (fun l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
                  l ≠ .contact l₀} => read (word l))
                (fun _ : Unit => read (atom γ)))
              (read (Q' (nativeReceivingRemainder D g w L p x)))) ∧
          (∑' l : {l : NativePositionShellLabel labels (C := NativePositionLocalLabel) 1 //
              l ≠ .contact l₀}, mass l) +
              nativeJetMass (m := 1) T κ ρ (R/2) (R/2) (fun _ : Fin 2 => [])
                (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤
            3 * ((64 * C₁ + 40 * C₂ * ∑' l, wt l) * ENNReal.ofReal θ *
              ENNReal.ofReal (A^2 / (c / 2 * (packet7C3Parameters D).sqrtDisc)) * M) := by
  obtain ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, HA⟩ := selectedPositionTorusSeedTrim_of_ordinaryReads P
  refine ⟨θ, Γ, κ₀, δ, hθ, hΓ, hκ₀, hδ, ?_⟩
  intro i g w j₀ base seed k hg D p c R ord track hBase hRows θ' Γ' κ' hBd hz' κ ρp M hκ hκc
    hρΓ hθM P₀ hP hCmp
  have hDirs := nativePositionTrackLabels_directions_length_le_two base hBase
  obtain ⟨hz, hEv⟩ := hBd
  have hdiv := nativeDivisor_ne_zero_of_stepRatio_le D g p hz
  have hdiv' := nativeDivisor_ne_zero_of_stepRatio_le D g (p+1) hz'
  have hR : 0 < R := by positivity
  have hsΓ : 1 ≤ Real.sqrt Γ := by simpa using Real.sqrt_le_sqrt hΓ
  have hρp : 0 < ρp := by linarith
  have hMtop : M < ⊤ := by
    refine lt_top_iff_ne_top.mpr fun h => ?_
    rw [h, ENNReal.mul_top (by simpa using hθ)] at hθM
    exact absurd hθM (by simp)
  filter_upwards [hEv, hRows, eventually_nativeSeedTrim_periodGuards D p,
    nativeJetFamilyMassAt_eventually_le_of_plane (ord.degree 0) (ord.positive 0) (ord.directions 0)
      (fun L => c/2*L) κ ρp R hκ.le (fun L => track L 0) P₀ M hP hCmp]
    with L hBdL hRowsL hPer hMassL
  obtain ⟨-, hBdL⟩ := hBdL
  obtain ⟨hL, hRT, hn, hmesh, hπ⟩ := hPer
  intro i1 i2 i3 T A ρ
  obtain ⟨hT1, hUV, hVac, hLog, -⟩ := @hBdL i1 i2 i3
  have hRT' : 0 < R * (c/2*L) := Fact.out
  have hMass : nativeJetFamilyMass (ord.degree 0) T κ ρp R R (ord.directions 0) (track L 0) ≤ M := by
    have h := hMassL
    simp only [nativeJetFamilyMassAt, dite_eq_left hRT'] at h
    exact h
  have hA : 0 < A := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt (1/2) = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have hρ : 0 < ρ := by positivity
  have hRes' : A/2 + 4 * Real.sqrt Γ ≤ A := by
    simp only [A]
    linarith
  have hResρ : ρ * Real.sqrt (1/2) + 4 * Real.sqrt Γ ≤ A := by
    rw [show ρ * Real.sqrt (1/2) = A/2 * (Real.sqrt 2 * Real.sqrt (1/2)) by ring, hs2, mul_one]
    exact hRes'
  have hGram : Γ ≤ (A/4)^2 := by
    have h1 : Real.sqrt Γ ≤ A/4 := by
      simp only [A]
      linarith
    calc Γ = Real.sqrt Γ ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ (A/4)^2 := pow_le_pow_left₀ (by linarith) h1 2
  let d (n : Fin 2) := if n = 0 then (1 : ℂ) else (nativeDivisor D g p)⁻¹
  have hReserve : A * Real.sqrt ‖d 0‖ ≤ ρp := by
    simp only [d, ↓reduceIte, norm_one, Real.sqrt_one, mul_one, A]
    linarith
  have hPrice : nativeJetFamilyMass (ord.degree 0) T κ A R R (ord.directions 0)
      (fun l => d 0 ^ (ord.degree 0 l/2) • track L 0 l) ≤ M :=
    (nativePosition_scaledInputFamilyMass_le_of_degreeReserve (ord.degree 0) (ord.even 0)
      (ord.directions 0) T κ R A ρp hA.le (d 0) hReserve (track L 0)).trans hMass
  have hMassFin := hMass.trans_lt hMtop
  have hYs (v : Finset (Fin (4*irDim c L))) :=
    summable_maskedCoord_of_mass (ord.degree 0) (ord.positive 0) c L T κ ρp R p hκ.le hρp hR
      (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
      (ord.colors 0) (ord.directions 0) (hDirs k 0) (track L 0) hMassFin v
  have hY (v : Finset (Fin (4*irDim c L))) :=
    hasSum_maskedCoord_of_maskedReads c L p
      (nativePositionTorusTrackRow base D k L i1.out 0 (track L))
      (nativePositionTorusTrackTarget D g w j₀ k L 0) (hRowsL i1.out 0) v
  have hVac' : ∀ k' < p, nativeReceivingVacuum D g L k' ≠ 0 := fun k' hk' => hVac k' (by omega)
  have hWin0 := lintegral_torusSteinerWeight_lt_top_of_familyMass (ord.degree 0) T κ ρp R hρp hR
    (ord.directions 0) (track L 0) hMassFin
  have hsmall : ENNReal.ofReal θ * nativeJetFamilyMass (ord.degree 0) T κ A R R (ord.directions 0)
      (fun l => d 0 ^ (ord.degree 0 l/2) • track L 0 l) ≤ 1/2 :=
    (mul_le_mul' le_rfl hPrice).trans hθM
  obtain ⟨γ, hγ, hmass⟩ := HA i g w p hg hz hdiv hdiv' hL hRT hn hmesh hπ κ hκ hκc ord (track L 0)
    (hDirs k 0) ρ (A/2) A hρ hResρ (by positivity) hA (by linarith) hGram hRes' hWin0
    hsmall (hPrice.trans_lt hMtop) hT1 hUV hVac' hLog hYs (fun v => hY v)
  refine ⟨γ, hγ, hmass.trans ?_⟩
  gcongr
  exact hPrice

end TiltedIsing.Impl.Reference.Packet7R1
