-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedJointReceiving
public import TiltedIsing.Impl.RG.RouteBReferenceUVFirstIdentification
public import TiltedIsing.Impl.RG.RouteBReferenceReceivingPlaneFourier
import TiltedIsing.Impl.RG.RouteBReferencePlaneTestedActivity
import TiltedIsing.Impl.RG.RouteBReferenceSelectedHistory
import TiltedIsing.Impl.Reference.W4FirstShellSharpRead
import TiltedIsing.Impl.Reference.SelectedComplexDisc

/-! # The localized receiving clauses on the selected plane state -/

public section

open MeasureTheory TiltedIsing.Impl.Height
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The localized selected state supplies the setwise and conserved receiving
clauses together with history integrability, measure-level
neutrality and a shape expansion of the prepared Fourier read. The setwise
and Fourier expansions use the same prepared words at every source order. -/
theorem packet9RouteB_selectedLocalizedReceiving_of_proposition10
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > 0, ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {x : ℝ // 0 < x}}
      (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (cap G : ℝ), 0 < cap → ∃ κ > 0, κ ≤ cap ∧ ∃ ρ ≥ (1 : ℝ), 20 * Real.sqrt G ≤ ρ ∧
      ∃ C > 0, ∃ δ > 0, ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), ‖g‖ < δ →
        let D := packet7C3SelectedChart P i
        (∀ ω, packet9InitialDensity D g ω ≠ 0) ∧
        ∀ (F : RouteBReferenceOrders) hfin (c : Fin 3 → Fin 2 → ℂ), F.PinnedViaUV D →
        ∀ M : ℕ, ∃ T Uord : State, T 0 = packet9RouteBReferencePlaneSeed D g c F hfin ∧
        ∀ j : ℕ,
          let B := prepared D g j (T j)
          let U : SelectedPlaneWords := fun f n β col =>
            ∑ π : Equiv.Perm (Fin f), ((π.sign : ℂ) / (f.factorial : ℂ)) •
              (B f n (fun l => (((β (π l)).1.1, !(β (π l)).1.2), (β (π l)).2)) col).map
                (fun x => x ∘ Sum.map π.symm id)
          let ok (V : SelectedPlaneWords) {f n : ℕ} {β : ReceiverLegs f}
              (d : SelectedPlaneShape (m := n) β) (col : Fin n → Fin 3) :=
            let G := selectedPlaneOccurrenceFamily d
            let Y := selectedPlaneVertexInput d V col
            ∀ H : histories d,
              Integrable (fun y : PlacedBlocks d.fields d.sources × (Fin H.1.val.toList.length → ℝ × ℝ) =>
                selectedPlaneOccurrenceFactor d * planeHistoryDensityAt D g j G d.pick
                  (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
                  (fun i l => selectedPlaneDirections (d.legs i l)) H.1.val H.2.val
                  (nativePositionHistoryPlacement G d.pick H 0 y.1 y.2))
                ((referenceUV_coefficientProduct Y).variation.prod (Measure.pi fun _ => (volume : Measure (ℝ × ℝ))))
          ‖nativeStepRatio D g j‖ ≤ 1/2 ∧
          (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin 0 → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j B ⟨f,0,p⟩) ≤ ENNReal.ofReal (C*‖g‖) ∧
          (∀ n ≤ M, (∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
            boundedSourceInputActivity M κ ρ 1 j B ⟨f,n,p⟩) < ⊤) ∧
          (∀ {f n : ℕ} (β : ReceiverLegs f) (col : Fin n → Fin 3) (d : SelectedPlaneShape (m := n) β),
            n ≤ M → Nonempty (Slots f n) → ok U d col) ∧
          (∀ f, 2 ≤ f → Even f → ∀ β col, B f 0 β col = Uord j f 0 β col) ∧
          (∀ m, m+1 = M → ∀ (a : Fin (m+1) → EdgeSourceProfiles) (k : ℕ+),
            let Shape := SelectedPlaneShape (m := m+1) (Fin.elim0 : Fin 0 → SelectedPlaneLeg)
            let ν (s : (Fin (m+1) → Fin 3) × Shape) :=
              selectedPlaneOccurrenceRow s.2 D g j U s.1 (.inr 0)
            let test (s : (Fin (m+1) → Fin 3) × Shape) (x : Pos 0 (m+1)) (z : Plane) :=
              ∏ i, packet9TransportedSourceR (fun r _ => if r = s.1 i then 1 else 0) (a i) k true
                (z + physical D (x (.inr i)))
            (∀ s, Integrable (Function.uncurry (test s)) ((ν s).variation.prod volume)) ∧
            Summable (fun s => ‖routeBTestedPlaneOccurrence D g j U a k s‖)) ∧
          ∃ W : SelectedPlaneWords,
            (∀ f n (hf : 2 ≤ f), Even f → n ≤ M → ∀ β col,
              IsFiniteMeasure (B f n β col).variation ∧ IsFiniteMeasure (U f n β col).variation ∧
              (∀ d : SelectedPlaneShape (m := n) β, ok B d col) ∧
              ((∑' d : SelectedPlaneShape (m := n) β,
                (selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,by omega⟩)).variation Set.univ) < ⊤) ∧
              (∀ E, MeasurableSet E → HasSum (fun d : SelectedPlaneShape (m := n) β =>
                selectedPlaneOccurrenceRow d D g j B col (.inl ⟨0,by omega⟩) E) (W f n β col E)) ∧
              (0 < n → T (j+1) f n β col = W f n β col) ∧
              (∀ (p : Slots f n → Plane), (∑ a, p a) = 0 →
                HasSum (fun d : SelectedPlaneShape (m := n) β =>
                  (1 + nativeStepRatio D g (j+1))⁻¹ ^ (f / 2) *
                    ((∏ i, planeDerivFactor (packet7C3Parameters D) (planeHalf_pos D)
                      (p (.inl i)) (selectedPlaneDirections (β i))) *
                      (selectedPlaneOccurrenceFactor d * ((selectedPlaneOccurrenceFamily d).wickSign *
                        ∑ σ, planeRoutedReadoutTerm D g j (selectedPlaneOccurrenceFamily d) d.pick 0
                          (selectedPlaneBlackColour d) (selectedPlaneWhiteColour d)
                          (fun i l => selectedPlaneDirections (d.legs i l)) d.sourceSlots
                          (selectedPlaneVertexInput d B col) p σ))))
                  (receiverLeaf D (prepared D g (j+1) W f n β col) (selectedPlaneDirections ∘ β) p -
                    receiverLeaf D (selectedP180KineticSubtraction D g (j+1) f n β col)
                      (selectedPlaneDirections ∘ β) p)) ∧
              (¬ PlaneFlavourNeutral D (Prod.fst ∘ β) → U f n β col = 0)) ∧
            let V := prepared D g (j+1) W
            ∀ f, 2 ≤ f → Even f → ∀ col : Fin 0 → Fin 3,
              (∀ β, IsFiniteMeasure (V f 0 β col).variation) ∧
              ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane), ∑ k, μ k = 0 →
                receiverAction D (prepared D g (j+1) (T (j+1))) col α μ = receiverAction D V col α μ := by
  obtain ⟨S,hS,H⟩ := packet9RouteB_selectedJointReceivingState_of_proposition10 support hsupport hPrinted
  obtain ⟨Sden,hSden,hDensity⟩ :=
    packet7C3NativeOneSourceComplexDisc_of_proposition10 support hsupport hPrinted
  refine ⟨min S Sden,lt_min hS hSden,?_⟩
  intro W b s P hs cap G hcap
  obtain ⟨r,rho,hDisc⟩ := hDensity P (hs.trans (min_le_right ..))
  obtain ⟨kI,hkI,hHistory⟩ := packet9RouteB_historyIntegrable_of_jointDegreeSums P
  obtain ⟨Ct,kT,hCt,hkT,hTest⟩ := packet9RouteBReferencePlaneTest_of_preparedSlices P
  let reserve := (4 * Real.sqrt (384 / Real.pi^2))^2
  obtain ⟨κ,hκ,hκcap,ρ,hρ,hρΓ,C,hC,d,hd,hState⟩ :=
    H P (hs.trans (min_le_left ..)) (min cap (min kI kT)) (max G reserve) (lt_min hcap (lt_min hkI hkT))
  let δ := min r (min d (1/(Ct*(2*C))))
  have hCtC : 0 < Ct*(2*C) := mul_pos hCt (by positivity)
  have hδ : 0 < δ := lt_min hDisc.1 (lt_min hd (div_pos one_pos hCtC))
  have hρG : 20*Real.sqrt G ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left G reserve)) (by norm_num)).trans hρΓ
  have hρA : 32*Real.sqrt (384 / Real.pi^2) ≤ ρ/2 := by
    have h := (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right G reserve))
      (show (0 : ℝ) ≤ 20 by norm_num)).trans hρΓ
    dsimp only [reserve] at h
    rw [Real.sqrt_sq (by positivity)] at h
    linarith [Real.sqrt_nonneg (384 / Real.pi^2)]
  refine ⟨κ,hκ,hκcap.trans (min_le_left ..),ρ,hρ,hρG,C,hC,δ,hδ,?_⟩
  intro i g hg D
  refine ⟨?_,?_⟩
  · intro ω
    have hgBall : (g : ℂ) ∈ Metric.ball 0 r := by
      simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real] using
        hg.trans_le (min_le_left r (min d (1/(Ct*(2*C)))))
    exact hDisc.2.2.1 i ω (g : ℂ) hgBall
  intro F hfin c hPin M
  have hgState : ‖g‖ < d := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hTestSmall : Ct*(2*(C*‖g‖)) < 1 := by
    calc
      _ = ‖g‖*(Ct*(2*C)) := by ring
      _ < 1 := (lt_div_iff₀ hCtC).mp (hg.trans_le ((min_le_right ..).trans (min_le_right ..)))
  obtain ⟨T,Uord,hT,hStep⟩ := hState i g hgState F hfin c hPin M
  refine ⟨T,Uord,hT,?_⟩
  intro j B U ok
  obtain ⟨hz,hOrd,hMass,hNeutral,hOrdEq,W,hRowMass,hW,hPos,hRead⟩ := hStep j
  have hz' : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hInt (f n : ℕ) := hHistory i g j M κ ρ B hκ.le (hκcap.trans ((min_le_right ..).trans (min_le_left ..)))
    (zero_lt_one.trans_le hρ) hz' hMass (f := f) (n := n)
  refine ⟨hz',hOrd,hMass,?_,hOrdEq,?_,W,?_,?_⟩
  · intro f n β col d hn hAnchor
    obtain ⟨anchor⟩ := hAnchor
    exact (hInt f n β col hn anchor d).2
  · intro m hm a k
    subst M
    let act (n : ℕ) := ∑' f, ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
      boundedSourceInputActivity (m+1) κ ρ 1 j B ⟨f,n,p⟩
    let price (n : ℕ) := if n = 0 then C*‖g‖ else (act n).toReal
    have hPrice (n : ℕ) : 0 ≤ price n := by
      unfold price
      split <;> positivity
    have hAct (n : ℕ) (hn : n ≤ m+1) : act n ≤ ENNReal.ofReal (price n) := by
      by_cases h : n = 0
      · subst n
        simpa only [price, ite_true] using hOrd
      · have hFinite : act n ≠ ⊤ := (hMass n hn).ne
        simp only [price, ite_eq_right h, ENNReal.ofReal_toReal hFinite, le_refl]
    have hSlice (f n : ℕ) (hn : n ≤ m+1) :
        (∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
          boundedSourceInputActivity (m+1) κ (2*(ρ/2)) 1 j B ⟨f,n,p⟩) ≤ ENNReal.ofReal (price n) := by
      rw [show (2:ℝ)*(ρ/2) = ρ by ring]
      exact (ENNReal.le_tsum (f := fun f => ∑' p : (Fin f → SelectedPlaneLeg) × (Fin n → Fin 3),
        boundedSourceInputActivity (m+1) κ ρ 1 j B ⟨f,n,p⟩) f).trans (hAct n hn)
    have hs : Ct*(2*price 0) < 1 := by simpa only [price, ite_true] using hTestSmall
    have hPair := hTest i g j m κ (ρ/2) B a k hκ.le
      (hκcap.trans ((min_le_right ..).trans (min_le_right ..)))
      (div_pos (zero_lt_one.trans_le hρ) (by norm_num)) hρA hz' price hPrice hs hSlice
    exact ⟨fun s => (hPair.1 s).2,hPair.2⟩
  · intro f n hf he hn β col
    let hfp := zero_lt_two.trans_le hf
    let a : Slots f n := .inl ⟨0,hfp⟩
    refine ⟨complexMeasure_isFiniteMeasure_variation _,complexMeasure_isFiniteMeasure_variation _,
      fun d => (hInt f n β col hn a d).1,hRowMass n hn f hfp β col,
      hW n hn f hfp β col,fun hn => hPos f n hn β col,?_,?_⟩
    · intro p hp
      have hOut := packet9ReferenceSuccessorSymbol_hasSum_of_occurrences D g j hz' β B col a
        (W f n β col) p hp (hRowMass n hn f hfp β col).ne
        (hW n hn f hfp β col) (fun _ _ => complexMeasure_isFiniteMeasure_variation _)
        (fun d => (hInt f n β col hn a d).1)
      let : IsFiniteMeasure (W f n β col).variation := complexMeasure_isFiniteMeasure_variation _
      rw [packet9RouteBReference_preparedPlaneLeaf_eq, add_sub_cancel_right]
      exact hOut.mul_left _
    · intro h
      exact packet9RouteBReference_alternated_eq_zero_of_not_neutral D B β col h
        (fun γ => hNeutral f n hf he hn γ col)
  · intro V f hf he col
    exact ⟨fun _ => complexMeasure_isFiniteMeasure_variation _,hRead f hf he col⟩

/-- For the band, a single dilation threshold controls each source
momentum and prevents reciprocal aliases for their total transfer. -/
theorem packet9RouteB_exists_dilation_for_allocationBand
    {m : ℕ} (hm : 3 ≤ m+1) {b R : ℝ} (hb : 0 < b) (hR : 0 ≤ R) :
    ∃ k₀ : ℕ+, ∀ k : ℕ+, k₀ ≤ k →
      3 ≤ m+1 ∧ R / ((k : ℕ) : ℝ) ≤ b ∧
        ((m+1 : ℕ) : ℝ) * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi := by
  let M : ℝ := (m+1 : ℕ)
  obtain ⟨n,hn⟩ := exists_nat_gt (max (R/b) (M*R/(2*Real.pi)))
  have hnPos : 0 < (n : ℝ) := (div_nonneg hR hb.le).trans_lt ((le_max_left ..).trans_lt hn)
  let k₀ : ℕ+ := ⟨n, by exact_mod_cast hnPos⟩
  refine ⟨k₀,?_⟩
  intro k hk
  have hkPos : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hnk : (n : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hk
  refine ⟨hm, (div_le_iff₀ hkPos).mpr ?_,?_⟩
  · exact ((div_le_iff₀ hb).mp ((le_max_left ..).trans (hn.le.trans hnk))).trans_eq (mul_comm ..)
  · change M * (R / ((k : ℕ) : ℝ)) < 2 * Real.pi
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hkPos).mpr
    have h := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp
      ((le_max_right ..).trans_lt (hn.trans_le hnk))
    simpa only [mul_comm (2 * Real.pi) ((k : ℕ) : ℝ)] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
