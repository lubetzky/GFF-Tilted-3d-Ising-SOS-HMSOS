-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeIncomingMarked
import TiltedIsing.Impl.Reference.W4DepthZeroRemaining
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix
import all TiltedIsing.Impl.Reference.NativeKineticForcingAssembly
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows

/-! # Ordinary and marked inputs at a common probe price -/

public section

open Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem planeMass_le_of_price {I : Type*} {m : ℕ} (f : I → ℕ)
    (κ κ' ρ ρ' R : ℝ) (hκ : κ ≤ κ') (hρ : 0 ≤ ρ) (hρ' : ρ ≤ ρ') (hR : 0 ≤ R)
    (dirs : ∀ l, Fin (f l) → List (Fin 2))
    (U : ∀ l, VectorMeasure ((Fin (f l) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hSlots : ∀ l, Nonempty (Fin (f l) ⊕ Fin m)) :
    nativeJetPlaneFamilyMass f κ ρ R R dirs U ≤ nativeJetPlaneFamilyMass f κ' ρ' R R dirs U := by
  refine (nativeJetPlaneFamilyMass_mono_spatial f hSlots hκ ρ R R dirs U).trans ?_
  unfold nativeJetPlaneFamilyMass
  exact ENNReal.tsum_le_tsum fun l => mul_le_mul' (ENNReal.ofReal_le_ofReal (by gcongr)) le_rfl

private theorem joined_masked_hasSum {I J : Fin 2 → Type}
    (ordinary : NativePositionWordLabels I) (marked : NativePositionWordLabels J)
    (u₀ : ∀ l : I 0, VectorMeasure ((Fin (ordinary.degree 0 l) ⊕ Fin 0) → ℝ × ℝ) ℂ)
    (u₁ : ∀ l : J 1, VectorMeasure ((Fin (marked.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (target : Fin 2 → ℂ)
    (h₀ : HasSum (fun l : I 0 => read (nativeSuccessorPairedJetWord c L T a
      (ordinary.colors 0 l) (ordinary.directions 0 l) (u₀ l))) (target 0))
    (h₁ : HasSum (fun l : J 1 => read (nativeSuccessorPairedJetWord c L T a
      (marked.colors 1 l) (marked.directions 1 l) (u₁ l))) (target 1)) :
    let labels := nativeColumnLabels ordinary marked
    let u := nativeColumnWords ordinary marked u₀ u₁
    ∀ m, HasSum (fun l => read (nativeSuccessorPairedJetWord c L T a
      (labels.colors m l) (labels.directions m l) (u m l))) (target m) := by
  intro labels u m
  refine Fin.cases h₀ (fun t => ?_) m
  obtain rfl : t = 0 := Fin.eq_zero t
  exact h₁

private theorem joined_input_read
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    {J : Fin 2 → Type} (marked : NativePositionWordLabels J)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (ordinary : ℝ → NativePositionWords (nativePositionTrackLabels base j).2)
    (u₁ : ℝ → ∀ l : J 1, VectorMeasure ((Fin (marked.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ) :
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    (∀ᶠ L in atTop, ∀ (hT : 0 < T L) (read : Alg (irDim c L) →ₗ[ℂ] ℂ),
      let Q := nativeReceivingLowModeProjection c L j
      (∀ x, read (Q x) = read x) →
      HasSum (fun l => read (nativePositionTorusTrackRow base D j L hT 0 (ordinary L) l))
        (read (Q (nativePositionTorusTrackTarget D g 1 0 j L 0)))) →
    (∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      let Q := nativeReceivingLowModeProjection c L j
      ∀ z : Finset (Fin (4 * irDim c L)),
        HasSum (fun l => (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
          (marked.colors 1 l) (marked.directions 1 l) (u₁ L l))))
          ((basis _).coord z (Q (gmt20NativeSourcePotential (packet7C3Parameters D)
            packet7C3UVProfile c packet7Gaussian g w w j L)))) →
    let labels := nativeColumnLabels (nativePositionTrackLabels base j).2 marked
    let u L := nativeColumnWords (nativePositionTrackLabels base j).2 marked (ordinary L 0) (u₁ L)
    ∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      let Q := nativeReceivingLowModeProjection c L j
      ∀ m (z : Finset (Fin (4 * irDim c L))),
        HasSum (fun l => (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors m l) (labels.directions m l) (u L m l))))
          ((basis _).coord z (Q (nativePositionTorusTrackTarget D g w 0 j L m))) := by
  intro c T a hOrd hMark labels u
  filter_upwards [hOrd, hMark] with L hOrdL hMarkL
  intro hL
  dsimp only
  intro m z
  let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
  let Q := nativeReceivingLowModeProjection c L j
  let ord := (nativePositionTrackLabels base j).2
  let read := (basis _).coord z ∘ₗ Q.toLinearMap
  let target (t : Fin 2) := nativePositionTorusTrackTarget D g w 0 j L t
  have hQ (Z : Alg (irDim c L)) : Q (Q Z) = Q Z := by
    simp only [Q, nativeReceivingLowModeProjection_eq]
    apply torus_apply_idempotent
    intro k
    split_ifs <;> norm_num
  have hMask (Z : Alg (irDim c L)) : read (Q Z) = read Z :=
    congrArg ((basis _).coord z) (hQ Z)
  have ho : HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
      (ord.colors 0 l) (ord.directions 0 l) (ordinary L 0 l))) (read (target 0)) := by
    have h := hOrdL Fact.out read hMask
    change HasSum _ (read (Q (nativePositionTorusTrackTarget D g 1 0 j L 0))) at h
    have heq : nativePositionTorusTrackTarget D g 1 0 j L 0 = target 0 := by
      simp only [target, nativePositionTorusTrackTarget, ite_eq_left rfl, if_true]
    rw [hMask, heq] at h
    exact h
  have hm : HasSum (fun l => read (nativeSuccessorPairedJetWord c L (T L) a
      (marked.colors 1 l) (marked.directions 1 l) (u₁ L l))) (read (target 1)) := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have heq : target 1 = gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
        c packet7Gaussian g w w j L := by
      simp only [target, c, nativePositionTorusTrackTarget, ite_eq_right h10, zero_add]
    rw [heq]
    simpa only [read, Q, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hMarkL hL z
  have h := joined_masked_hasSum ord marked (ordinary L 0) (u₁ L) c L (T L) a read
    (read ∘ target) ho hm m
  simpa only [read, Q, target, Function.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] using h

private theorem masked_input_mass {I : Fin 2 → Type} (labels : NativePositionWordLabels I)
    (hDirs : ∀ m l k, (labels.directions m l k).length ≤ 2)
    (D : AdaptedInfraredCutoffData) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 < ρ)
    (u : ℝ → NativePositionWords labels) (v : NativePositionWords labels) :
    let c := packet7InitialRadius D
    let T (L : ℝ) := c/2*L
    let R := ((2 : ℝ)^j)⁻¹
    let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
    (∀ m, nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R (labels.directions m) (v m) < ⊤) →
    (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (u L m - v m)) atTop (𝓝 0)) →
    ∀ᶠ L in atTop, ∀ hL : 0 < L,
      letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
      let Q := nativeReceivingLowModeProjection c L j
      (∀ m l, IsFiniteMeasure (u L m l).variation) ∧
      ∀ m (z : Finset (Fin (4 * irDim c L))),
        Summable (fun l => ‖(basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
          (labels.colors m l) (labels.directions m l) (u L m l)))‖) := by
  intro c T R a hP hCmp
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSlots m (l) : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) :=
    ⟨.inl ⟨0, labels.positive m l⟩⟩
  have hMass (m : Fin 2) := nativeJetFamilyMassAt_price_eventually_le_of_comparison
    (labels.degree m) (labels.even m) (hSlots m) (labels.directions m)
    T κ ρ ρ R hκ.le hρ.le le_rfl (fun L => u L m) (v m) (hCmp m) 1 (by simp)
  filter_upwards [eventually_all.mpr hMass] with L hML
  intro hL
  let : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
  let : Fact (0 < R*T L) := ⟨mul_pos hR Fact.out⟩
  have hFinite (m : Fin 2) : nativeJetFamilyMass (labels.degree m) (T L) κ ρ R R
      (labels.directions m) (u L m) < ⊤ := by
    have h := (hML m).trans_lt (ENNReal.add_lt_top.mpr ⟨hP m, ENNReal.one_lt_top⟩)
    simpa only [nativeJetFamilyMassAt, dite_eq_left (Fact.out : 0 < R*T L)] using h
  constructor
  · intro m l
    exact isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
      (labels.positive m l) (labels.directions m l) (u L m l) ((ENNReal.le_tsum l).trans_lt (hFinite m))
  · intro m z
    exact summable_maskedCoord_of_mass (labels.degree m) (labels.positive m) c L (T L) κ ρ R j
      hκ.le hρ hR a (labels.colors m) (labels.directions m) (hDirs m) (u L m) (hFinite m) z

/-- The ordinary and marked actual incoming words have simultaneous
weighted comparisons at any prescribed spatial cap and degree reserve.
The ordinary small mass and the signed masked readouts use the same chart. -/
theorem routeB_selectedNativeProbeInputs_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      ∃ d B κ ρ : ℝ, 0 < d ∧ 0 < B ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20 * Real.sqrt G ≤ ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T (L : ℝ) := c/2*L
        let R := ((2 : ℝ)^j)⁻¹
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        ‖nativeStepRatio D g j‖ ≤ 1/201 ∧
        ∃ (I : Fin 2 → Type) (labels : NativePositionWordLabels I)
          (u : ℝ → NativePositionWords labels) (v : NativePositionWords labels),
          (∀ m l k, (labels.directions m l k).length ≤ 2) ∧
          nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (v 0) ≤
            ENNReal.ofReal (B * ‖g‖) ∧
          nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) (v 1) < ⊤ ∧
          (∀ m, Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L) κ ρ R R
            (labels.directions m) (u L m - v m)) atTop (𝓝 0)) ∧
          ∀ᶠ L in atTop, ∀ hL : 0 < L,
            letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
            let Q := nativeReceivingLowModeProjection c L j
            (∀ m l, IsFiniteMeasure (u L m l).variation) ∧
            ∀ m (z : Finset (Fin (4 * irDim c L))),
              let row (l : I m) := (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
                (labels.colors m l) (labels.directions m l) (u L m l)))
              let target := nativePositionTorusTrackTarget D g w 0 j L m
              Summable (fun l => ‖row l‖) ∧ HasSum row ((basis _).coord z (Q target)) := by
  classical
  obtain ⟨S₀, hS₀, hOrdinary⟩ :=
    selectedNativeColumnOrdinaryPrefix_of_proposition10 support hsupport hPrinted
  obtain ⟨S₁, hS₁, hMarked⟩ :=
    routeB_selectedNativeIncomingMarked_of_proposition10 support hsupport hPrinted
  refine ⟨min S₀ S₁, lt_min hS₀ hS₁, ?_⟩
  intro W b s P hs G cap hcap
  obtain ⟨dO, A, B, κO, ρO, hdO, hA, hB, hκO, hCapO, hρO, hGramO, U, V, hCarry, hOrd⟩ :=
    hOrdinary P (hs.trans (min_le_left ..)) G cap hcap
  obtain ⟨dM, κM, ρM, hdM, hκM, _, hρM, hGramM, hMark⟩ :=
    hMarked P (hs.trans (min_le_right ..)) G cap hcap
  let κ := min κO κM
  let ρ := min ρO ρM
  have hκ : 0 < κ := lt_min hκO hκM
  have hρ : 0 < ρ := lt_min hρO hρM
  refine ⟨min dO dM, B, κ, ρ, lt_min hdO hdM, hB, hκ, (min_le_left ..).trans hCapO,
    hρ, le_min hGramO hGramM, ?_⟩
  intro i w g hg j D c T R a
  let gO : ball (0 : ℂ) dO := ⟨g, ball_subset_ball (min_le_left ..) hg⟩
  obtain ⟨hz, _, hRead₀, hCmp₀, hMass₀⟩ := hOrd i gO j
  refine ⟨hz, ?_⟩
  obtain ⟨J, marked, u₁, v₁, hDirs₁, hMass₁, hCmp₁, hRead₁⟩ :=
    hMark i w g (ball_subset_ball (min_le_right ..) hg) j
  let base := nativePositionOrdinaryTrackSeedLabels
  let ord := (nativePositionTrackLabels base j).2
  let u₀ (L : ℝ) := nativePositionTorusTrack base D g 0 (U i gO) j L 0
  let v₀ := nativePositionPlaneTrack base D g 1 0 (V i gO) j 0
  let labels := nativeColumnLabels ord marked
  let u L := nativeColumnWords ord marked (u₀ L) (u₁ L)
  let v := nativeColumnWords ord marked v₀ v₁
  let κm (m : Fin 2) := if m = 0 then κO else κM
  let ρm (m : Fin 2) := if m = 0 then ρO else ρM
  have hκm (m : Fin 2) : κ ≤ κm m := by
    fin_cases m
    · exact min_le_left ..
    · exact min_le_right ..
  have hρm (m : Fin 2) : ρ ≤ ρm m := by
    fin_cases m
    · exact min_le_left ..
    · exact min_le_right ..
  have hR : 0 < R := inv_pos.mpr (pow_pos zero_lt_two _)
  have hSlots m (l) : Nonempty (Fin (labels.degree m l) ⊕ Fin m.val) :=
    ⟨.inl ⟨0, labels.positive m l⟩⟩
  have hCmp (m : Fin 2) : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L)
      κ ρ R R (labels.directions m) (u L m - v m)) atTop (𝓝 0) := by
    as_aux_lemma =>
      have hRef : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree m) (T L)
          (κm m) (ρm m) R R (labels.directions m) (u L m - v m)) atTop (𝓝 0) := by
        fin_cases m
        · exact hCmp₀
        · exact hCmp₁
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRef (fun _ => bot_le) fun L => ?_
      refine (nativeJetFamilyMassAt_mono_degreeWeight (labels.degree m) (T L)
        κ ρ (ρm m) R R hρ.le (hρm m) hR.le (labels.directions m) _).trans ?_
      exact nativeJetFamilyMassAt_mono_spatial (labels.degree m) (hSlots m) (T L)
        (hκm m) (ρm m) R R (labels.directions m) _
  have hPrice (m : Fin 2) := planeMass_le_of_price (labels.degree m) κ (κm m) ρ (ρm m) R
    (hκm m) hρ.le (hρm m) hR.le (labels.directions m) (v m) (hSlots m)
  have h₀ : nativeJetPlaneFamilyMass (labels.degree 0) κ ρ R R (labels.directions 0) (v 0) ≤
      ENNReal.ofReal (B * ‖g‖) := (hPrice 0).trans hMass₀
  have h₁ : nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) (v 1) < ⊤ :=
    (hPrice 1).trans_lt hMass₁
  have hDirs m : ∀ l k, (labels.directions m l k).length ≤ 2 := by
    fin_cases m
    · exact nativePositionTrackLabels_directions_length_le_two base (fun _ _ _ => Nat.zero_le _) j 0
    · exact hDirs₁
  refine ⟨_, labels, u, v, hDirs, h₀, h₁, hCmp, ?_⟩
  have hPlane (m : Fin 2) : nativeJetPlaneFamilyMass (labels.degree m) κ ρ R R
      (labels.directions m) (v m) < ⊤ := by
    fin_cases m
    · exact h₀.trans_lt ENNReal.ofReal_lt_top
    · exact h₁
  have hFinite := masked_input_mass labels hDirs D j κ ρ hκ hρ u v hPlane hCmp
  have hSigned := joined_input_read base marked D g w j
    (fun L => nativePositionTorusTrack base D g 0 (U i gO) j L) u₁
    hRead₀ (hRead₁.mono fun L h hL z => ((h hL).2 z).2)
  filter_upwards [hFinite, hSigned] with L hFL hSL
  intro hL
  exact ⟨(hFL hL).1, fun m z => ⟨(hFL hL).2 m z, hSL hL m z⟩⟩

end TiltedIsing.Impl.Reference.Packet7R1
