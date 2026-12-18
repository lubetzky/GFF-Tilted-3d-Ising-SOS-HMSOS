-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceNativeColumnWords
public import TiltedIsing.Impl.RG.RouteBReferenceNativeProbeBirthRows
import all TiltedIsing.Impl.Reference.SelectedCenteredPairedInput
import TiltedIsing.Impl.Reference.PositionShellSectorReadout
import all TiltedIsing.Impl.Reference.PositionTorusTrack
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedInput
import all TiltedIsing.Impl.Reference.NativeSuccessorMaskedRows
import TiltedIsing.Impl.RG.DensityReferenceVolume

/-! # The current marked input assembled from its signed birth columns -/

public section

open Filter MeasureTheory Metric
open scoped Topology ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

private theorem routeB_pairedJetWord_smul {f m : ℕ} (c L T : ℝ) [Fact (0 < T)]
    (a z : ℂ) (β : Fin f → Bool × Bool) (d : Fin f → List (Fin 2))
    (U : VectorMeasure ((Fin f ⊕ Fin m) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] :
    nativeSuccessorPairedJetWord c L T a β d (z • U) =
      z • nativeSuccessorPairedJetWord c L T a β d U := by
  apply (basis _).ext_elem_iff.mpr
  intro u
  change (basis _).coord u (nativeSuccessorPairedJetWord c L T a β d (z • U)) =
    (basis _).coord u (z • nativeSuccessorPairedJetWord c L T a β d U)
  rw [map_smul, coord_nativeSuccessorPairedJetWord, coord_nativeSuccessorPairedJetWord]
  let F := nativeOrdinaryLabelledRetainedRead c L T a ((basis _).coord u) β
    (fun i => (d i).map ![(1,0),(0,1)])
  obtain ⟨hm, B, hB⟩ := nativeOrdinaryLabelledRetainedRead_measurable_bounded c L T a
    ((basis _).coord u) β (fun i => (d i).map ![(1,0),(0,1)])
  have hF : Measurable (fun y : (Fin f ⊕ Fin m) → ℝ × ℝ => F (y ∘ Sum.inl)) :=
    hm.comp (Measurable.of_eval fun l => measurable_pi_apply (Sum.inl l : Fin f ⊕ Fin m))
  have : IsFiniteMeasure (referenceUV_restoreCoefficient T U).variation :=
    isFiniteMeasure_of_le _ (referenceUV_restoreCoefficient_variation_le T U)
  unfold nativeSuccessorPairedJetCoord
  rw [referenceUV_restoreCoefficient_smul]
  exact pair_smul_coefficient _ _ hF B (fun y => hB (y ∘ Sum.inl)) z

private theorem incoming_sum (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (L : ℝ)
    (j : ℕ) (hq : packet7C3ComplexOutgoingDensity D g 0 w ≠ 0) :
    let q := packet7C3ComplexOutgoingDensity D g 0 w
    let b := nativeFiniteDensity D g w L
    (∑ t : Unit ⊕ (Fin j ⊕ Unit), match t with
      | .inl _ => q • nativeInitialIterate D g w L j
      | .inr (.inl k) => (q * b k.val) •
          (if j = k.val then nativeSourceUnit D g w L k.val else nativeBirthIterate D g w L j k.val)
      | .inr (.inr _) => (q * b j) • nativeSourceUnit D g w L j) =
        gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
          (packet7InitialRadius D) packet7Gaussian g w w j L := by
  classical
  intro q b
  have hne (k : Fin j) : j ≠ k.val := k.isLt.ne'
  rw [routeB_nativeIncomingMarked_eq_signed_birth_rows D g w L j hq]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, hne, ite_false, smul_add,
    Finset.smul_sum, smul_smul]
  let term (k : ℕ) := (q * b k) • nativeBirthIterate D g w L j k
  change q • nativeInitialIterate D g w L j + ((∑ k : Fin j, term k.val) +
    (q * b j) • nativeSourceUnit D g w L j) = _
  rw [Fin.sum_univ_eq_sum_range, ← add_assoc]

private theorem scaled_column_sum {B : Type} [Fintype B] {J : B → Type}
    (c L T : ℝ) [Fact (0 < T)] (a : ℂ)
    (f : ∀ b, J b → ℕ) (color : ∀ b l, Fin (f b l) → Bool × Bool)
    (dirs : ∀ b l, Fin (f b l) → List (Fin 2))
    (U : ∀ b l, VectorMeasure ((Fin (f b l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hFin : ∀ b l, IsFiniteMeasure (U b l).variation)
    (q : B → ℂ) (x : B → Alg (irDim c L)) (read : Alg (irDim c L) →ₗ[ℂ] ℂ)
    (hRead : ∀ b, HasSum (fun l : J b =>
      read (nativeSuccessorPairedJetWord c L T a (color b l) (dirs b l) (U b l))) (read (x b))) :
    let row (l : Σ b, J b) := read
      (nativeSuccessorPairedJetWord c L T a (color l.1 l.2) (dirs l.1 l.2) (q l.1 • U l.1 l.2))
    Summable (fun l => ‖row l‖) →
    HasSum row (read (∑ b, q b • x b)) := by
  classical
  intro row hAbs
  have hFibre (b : B) : HasSum (fun l : J b => row ⟨b,l⟩) (read (q b • x b)) := by
    rw [map_smul, smul_eq_mul]
    refine ((hRead b).mul_left (q b)).congr_fun fun l => ?_
    letI := hFin b l
    simp only [row, routeB_pairedJetWord_smul, map_smul, smul_eq_mul]
  rw [map_sum]
  exact (hasSum_fintype (fun b : B => read (q b • x b))).sigma_of_hasSum hFibre hAbs.of_norm

/-- The initial column and each birth carry their actual finite-volume
density until the period limit. Their finite union reconstructs the
masked incoming marked potential and has a plane comparison at that depth. -/
theorem routeB_selectedNativeIncomingMarked_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (G cap : ℝ), 0 < cap →
      ∃ d κ ρ : ℝ, 0 < d ∧ 0 < κ ∧ κ ≤ cap ∧ 0 < ρ ∧ 20 * Real.sqrt G ≤ ρ ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (w : ℤˣ) (g : ℂ),
        g ∈ ball (0 : ℂ) d → ∀ (j : ℕ),
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let T (L : ℝ) := c/2*L
        let R := ((2 : ℝ)^j)⁻¹
        let a : ℂ := (Real.sqrt ((c/2)^3 * (packet7C3Parameters D).sqrtDisc) : ℂ)⁻¹
        ∃ (I : Fin 2 → Type) (labels : NativePositionWordLabels I)
          (u : ℝ → ∀ l : I 1, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ)
          (v : ∀ l : I 1, VectorMeasure ((Fin (labels.degree 1 l) ⊕ Fin 1) → ℝ × ℝ) ℂ),
          (∀ l k, (labels.directions 1 l k).length ≤ 2) ∧
          nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) v < ⊤ ∧
          Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ R R
            (labels.directions 1) (u L - v)) atTop (𝓝 0) ∧
          ∀ᶠ L in atTop, ∀ hL : 0 < L,
            letI : Fact (0 < T L) := ⟨mul_pos (half_pos (packet7InitialRadius_pos D)) hL⟩
            let Q := nativeReceivingLowModeProjection c L j
            (∀ l, IsFiniteMeasure (u L l).variation) ∧
            ∀ z : Finset (Fin (4 * irDim c L)),
              let row (l : I 1) := (basis _).coord z (Q (nativeSuccessorPairedJetWord c L (T L) a
                (labels.colors 1 l) (labels.directions 1 l) (u L l)))
              Summable (fun l => ‖row l‖) ∧
              HasSum row ((basis _).coord z (Q (gmt20NativeSourcePotential (packet7C3Parameters D)
                packet7C3UVProfile c packet7Gaussian g w w j L))) := by
  classical
  obtain ⟨S, hS, hSelected⟩ := routeB_selectedNativeColumnWords_of_proposition10 support hsupport hPrinted
  obtain ⟨S', hS', hVolume⟩ :=
    selectedNativeFiniteDensity_tendsto_allChiralities_of_proposition10 support hsupport hPrinted
  refine ⟨min S S', lt_min hS hS', ?_⟩
  intro W b s P hs G cap hcap
  obtain ⟨dC, κ, ρ, hdC, hκ, hκcap, hρ, hG, hColumn⟩ :=
    hSelected P (hs.trans (min_le_left ..)) G cap hcap
  obtain ⟨dV, hdV, hLimit⟩ := hVolume P (hs.trans (min_le_right ..))
  obtain ⟨dG, hdG, hGuards⟩ := selectedNativeUVRestart_initialColumn_guards P
  let d := min dC (min dV dG)
  refine ⟨d, κ, ρ, lt_min hdC (lt_min hdV hdG), hκ, hκcap, hρ, hG, ?_⟩
  intro i w g hg j D c T R a
  let q := packet7C3ComplexOutgoingDensity D g 0 w
  have hgC : g ∈ ball (0 : ℂ) dC := ball_subset_ball (by simp [d]) hg
  have hq : q ≠ 0 := (hGuards i w g (ball_subset_ball (by simp [d]) hg)).2.1
  have hDensity := hLimit i g (ball_subset_ball (by simp [d]) hg) w
  let Birth := Unit ⊕ (Fin j ⊕ Unit)
  let birth : Birth → Option ℕ
    | .inl _ => none
    | .inr (.inl t) => some t.val
    | .inr (.inr _) => some j
  have hBirth (b : Birth) : (birth b).getD 0 ≤ j := by
    rcases b with _ | (t | _)
    · simp [birth]
    · exact t.isLt.le
    · exact le_rfl
  choose J col U V hDirs hPlane hCmp hRead using
    fun b : Birth => hColumn i w g hgC (birth b) j (hBirth b)
  let I (m : Fin 2) := Σ b : Birth, J b m
  let labels : NativePositionWordLabels I :=
    { degree := fun m l => (col l.1).degree m l.2
      colors := fun m l => (col l.1).colors m l.2
      directions := fun m l => (col l.1).directions m l.2
      even := fun m l => (col l.1).even m l.2
      positive := fun m l => (col l.1).positive m l.2 }
  let qT (L : ℝ) (b : Birth) := match b with
    | .inl _ => q
    | .inr (.inl t) => q * nativeFiniteDensity D g w L t.val
    | .inr (.inr _) => q * nativeFiniteDensity D g w L j
  let qP (b : Birth) := match b with
    | .inl _ => q
    | .inr (.inl t) => q * packet7C3ComplexDensity D g t.val w
    | .inr (.inr _) => q * packet7C3ComplexDensity D g j w
  let u (L : ℝ) (l : I 1) := qT L l.1 • U l.1 L l.2
  let v (l : I 1) := qP l.1 • V l.1 l.2
  have hScaled (b : Birth) := routeB_nativeColumnMass_tendsto_of_amplitude_limit
    ((col b).degree 1) ((col b).directions 1) T κ ρ R hκ.le
    (fun _ => ⟨.inr 0⟩) (U b) (V b) (fun L => qT L b) (qP b)
    (by
      rcases b with _ | (t | _)
      · exact tendsto_const_nhds
      · exact (hDensity t.val).const_mul q
      · exact (hDensity j).const_mul q)
    (hPlane b) (hCmp b)
  have hDir : ∀ l k, (labels.directions 1 l k).length ≤ 2 := fun l => hDirs l.1 l.2
  have hVfinite : nativeJetPlaneFamilyMass (labels.degree 1) κ ρ R R (labels.directions 1) v < ⊤ := by
    unfold nativeJetPlaneFamilyMass
    rw [ENNReal.tsum_sigma', tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun b _ => (hScaled b).1
  have hUV : Tendsto (fun L => nativeJetFamilyMassAt (labels.degree 1) (T L) κ ρ R R
      (labels.directions 1) (u L - v)) atTop (𝓝 0) := by
    have hSum := tendsto_finsetSum Finset.univ (fun b _ => (hScaled b).2)
    simp only [Finset.sum_const_zero] at hSum
    refine hSum.congr fun L => ?_
    unfold nativeJetFamilyMassAt
    by_cases hL : 0 < R*T L
    · simp only [dite_eq_left hL, nativeJetFamilyMass]
      symm
      rw [ENNReal.tsum_sigma', tsum_fintype]
      rfl
    · simp [hL]
  refine ⟨I, labels, u, v, hDir, hVfinite, hUV, ?_⟩
  · let x (b : Birth) (L : ℝ) := match birth b with
      | none => nativeInitialIterate D g w L j
      | some t => if j = t then nativeSourceUnit D g w L t else nativeBirthIterate D g w L j t
    have hR : 0 < R := by dsimp [R]; positivity
    have hMass (b : Birth) := nativeJetFamilyMassAt_price_eventually_le_of_comparison
      ((col b).degree 1) ((col b).even 1) (fun _ => ⟨.inr 0⟩) ((col b).directions 1)
      T κ ρ ρ R hκ.le hρ.le le_rfl (U b) (V b) (hCmp b) 1 (by simp)
    have hJoined := nativeJetFamilyMassAt_price_eventually_le_of_comparison
      (labels.degree 1) (labels.even 1) (fun _ => ⟨.inr 0⟩) (labels.directions 1)
      T κ ρ ρ R hκ.le hρ.le le_rfl u v hUV 1 (by simp)
    filter_upwards [eventually_all.mpr hMass, eventually_all.mpr hRead, hJoined]
      with L hML hRL hJL
    intro hL
    have hT : 0 < T L := mul_pos (half_pos (packet7InitialRadius_pos D)) hL
    have : Fact (0 < T L) := ⟨hT⟩
    have : Fact (0 < R*T L) := ⟨mul_pos hR hT⟩
    let Q := nativeReceivingLowModeProjection c L j
    have hF : nativeJetFamilyMass (labels.degree 1) (T L) κ ρ R R
        (labels.directions 1) (u L) < ⊤ := by
      simpa only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] using
        hJL.trans_lt (ENNReal.add_lt_top.mpr ⟨hVfinite, ENNReal.one_lt_top⟩)
    have hMeasure (l : I 1) : IsFiniteMeasure (u L l).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
        (labels.positive 1 l) (labels.directions 1 l) (u L l) ((ENNReal.le_tsum l).trans_lt hF)
    refine ⟨hMeasure, fun z => ?_⟩
    let read := (basis _).coord z ∘ₗ Q.toLinearMap
    have hMask (Z : Alg (irDim c L)) : read (Q Z) = read Z := by
      apply congrArg ((basis _).coord z)
      simp only [Q, nativeReceivingLowModeProjection_eq]
      apply torus_apply_idempotent
      intro k
      split_ifs <;> norm_num
    have hAbs := summable_maskedCoord_of_mass (labels.degree 1) (labels.positive 1) c L (T L)
      κ ρ R j hκ.le hρ hR a (labels.colors 1) (labels.directions 1) hDir (u L) hF z
    refine ⟨hAbs, ?_⟩
    have hFinite (b : Birth) : nativeJetFamilyMass ((col b).degree 1) (T L) κ ρ R R
          ((col b).directions 1) (U b L) < ⊤ := by
      have h := (hML b).trans_lt (ENNReal.add_lt_top.mpr ⟨hPlane b, ENNReal.one_lt_top⟩)
      simpa only [nativeJetFamilyMassAt, dite_eq_left (mul_pos hR hT)] using h
    have hInputFinite (b : Birth) (l : J b 1) : IsFiniteMeasure (U b L l).variation :=
      isFiniteMeasure_variation_of_nativeJetMass_lt_top (T L) κ ρ R R hκ.le hρ hR
        ((col b).positive 1 l) ((col b).directions 1 l) (U b L l)
        ((ENNReal.le_tsum l).trans_lt (hFinite b))
    have hAssembly : (∑ b : Birth, qT L b • x b L) =
        gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile c packet7Gaussian g w w j L := by
      rw [← incoming_sum D g w L j hq]
      apply Finset.sum_congr rfl
      rintro (_ | (t | _)) _
      · rfl
      · rfl
      · simp only [qT, x, birth, q, if_pos rfl]
    let term (l : Σ b : Birth, J b 1) := read
      (nativeSuccessorPairedJetWord c L (T L) a ((col l.1).colors 1 l.2)
        ((col l.1).directions 1 l.2) (qT L l.1 • U l.1 L l.2))
    have hAbs' : Summable (fun l => ‖term l‖) := by
      simpa only [labels, u, I, term, read, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Q] using hAbs
    have hOuter : HasSum term (read (∑ b : Birth, qT L b • Q (x b L))) :=
      scaled_column_sum (J := fun b : Birth => J b 1) c L (T L) a
        (fun b => (col b).degree 1) (fun b => (col b).colors 1) (fun b => (col b).directions 1)
        (fun b => U b L) hInputFinite (qT L) (fun b => Q (x b L)) read
        (fun b => (hRL b hL).2 read hMask) hAbs'

    have hTarget : (∑ b : Birth, qT L b • Q (x b L)) =
        Q (gmt20NativeSourcePotential (packet7C3Parameters D) packet7C3UVProfile
          c packet7Gaussian g w w j L) := by
      rw [← hAssembly, map_sum]
      simp only [map_smul]
    rw [hTarget, hMask] at hOuter
    simpa only [labels, u, I, term, read, LinearMap.comp_apply, AlgHom.toLinearMap_apply, Q] using hOuter

end TiltedIsing.Impl.Reference.Packet7R1
