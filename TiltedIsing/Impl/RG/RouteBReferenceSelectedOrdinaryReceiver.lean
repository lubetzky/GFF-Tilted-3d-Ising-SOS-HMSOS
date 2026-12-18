-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceSelectedQuadraticMatch
public import TiltedIsing.Impl.RG.RouteBReferenceSelectedQuarticMatch
public import TiltedIsing.Impl.RG.RouteBReferenceNativeShellReceiverMatch
public import TiltedIsing.Impl.RG.RouteBReferencePlaneFibreMass
public import TiltedIsing.Impl.RG.RouteBReferenceContractedMass
import TiltedIsing.Impl.RG.RouteBReferenceNativeConservedSeries
import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedPlaneContactClassification
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre
import TiltedIsing.Impl.Reference.PlaneMassMoments
import TiltedIsing.Impl.Reference.PositionPlaneSubsetMass
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # Conserved ordinary receiver matching at the selected chart -/

public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

private theorem groupedWord_order_eq
    {I : Fin 2 → Type} (L : NativePositionWordLabels I)
    (hd : ∀ t k, (L.directions 0 t k).length ≤ 2) (t : I 0) :
    ordinaryJetOrder (selectedPlaneDirections ∘ (nativePositionGroupedWordIndex L hd t).2) =
      ordinaryJetOrder (L.directions 0 t) := by
  exact Finset.sum_congr rfl fun k _ =>
    (List.perm_iff_count.mpr (receiverJet_counts _ _ (hd t k))).length_eq

/-- Complete ordinary receiver matching for the generated and native
successors on one selected chart. The absolute activity and setwise
reads are taken before preparation and at the same spatial price. -/
theorem packet9RouteB_selectedOrdinaryReceiver_eq_of_activity_and_setwise
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ κ₀ > 0, ∃ θ > 0, ∃ Γ ≥ 1, ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g : ℝ) (j : ℕ) (κ ρ : ℝ), 0 < κ → κ ≤ κ₀ → 20 * Real.sqrt Γ ≤ ρ →
      let D := packet7C3SelectedChart P i
      let R := ((2 : ℝ)^j)⁻¹
      ‖nativeStepRatio D g j‖ ≤ 1/4 →
      ∀ {I : Fin 2 → Type} [Countable (I 0)] (L : NativePositionWordLabels I)
        (Y : NativePositionWords L) (U V W : SelectedPlaneWords)
        (hd : ∀ t k, (L.directions 0 t k).length ≤ 2),
      let O := nativePositionShellWordLabels L nativePositionLocalWordLabels
      let a := nativePositionPrescribedContacts D g 1 (j+1)
      let Z := nativePositionShellRowsP L nativePositionLocalWordLabels D g j Y a
      ∀ [Countable (NativePositionShellLabel L (C := NativePositionLocalLabel) 0)]
        (hOut : ∀ t k, (O.directions 0 t k).length ≤ 2),
      let u (l : I 0) : SectorWord 0 := ⟨L.degree 0 l,(nativePositionGroupedWordIndex L hd l).2,Fin.elim0⟩
      let v (l : NativePositionShellLabel L (C := NativePositionLocalLabel) 0) : SectorWord 0 :=
        ⟨O.degree 0 l,(nativePositionGroupedWordIndex O hOut l).2,Fin.elim0⟩
      let Occ := (Fin 0 → Fin 3) × Packet9RouteBPositiveOccurrence 0
      let w (x : Occ) : SectorWord 0 := ⟨x.2.1.val,x.2.2.1,x.1⟩
      let row (x : Occ) := selectedPlaneOccurrenceRow x.2.2.2 D g j U x.1 (.inl ⟨0,x.2.1.property⟩)
      let E := nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0) (Y 0)
      E < ⊤ → ENNReal.ofReal θ * E ≤ 1/2 →
      nativeJetPlaneFamilyMass (O.degree 0) κ ρ (R/2) (R/2) (O.directions 0) (Z 0) < ⊤ →
      nativeJetPlaneFamilyMass (fun x => (w x).1) κ (3*ρ/4) R R
        (fun x => selectedPlaneDirections ∘ (w x).2.1) row < ⊤ →
      (∀ l, PlaneFlavourNeutral D (L.colors 0 l) ∨ Y 0 l = 0) →
      (∀ l, nativePositionShellTaylorContacts L (nativePositionShellGeometryP D g j)
        nativePositionTrimGeometryP (nativeDivisor D g j) (nativeDivisor D g (j+1)) Y 0 l -
          nativePositionKineticContacts D g (j+1) 0 l = a 0 l) →
      (∀ q S, MeasurableSet S → HasSum (fun t : u ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (Y 0 t.val)) S) (U q.1 0 q.2.1 q.2.2 S)) →
      (∀ q S, MeasurableSet S → HasSum (fun t : v ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (Z 0 t.val)) S) (V q.1 0 q.2.1 q.2.2 S)) →
      (∀ q S, MeasurableSet S → HasSum (fun t : w ⁻¹' {q} =>
        (cast (congrArg (fun q : SectorWord 0 => VM q.1 0) t.property) (row t.val)) S) (W q.1 0 q.2.1 q.2.2 S)) →
      ∀ {f : ℕ}, 2 ≤ f → Even f → ∀ (α : Fin f → Bool × Bool) (μ : Slots f 0 → Plane),
        (∑ k, μ k) = 0 →
        receiverAction D V Fin.elim0 α μ = receiverAction D (prepared D g (j+1) W) Fin.elim0 α μ := by
  obtain ⟨κ₂,hκ₂,θ₂,hθ₂,Γ₂,hΓ₂,H₂⟩ := packet9RouteB_selectedPreparedQuadraticLocal_zero P
  obtain ⟨κ₄,hκ₄,θ₄,hθ₄,Γ₄,hΓ₄,H₄⟩ := packet9RouteB_selectedPreparedQuarticLocal_eq P
  obtain ⟨κL,hκL,HL⟩ := packet9RouteB_generatedOrdinaryLocal_hasSum_conservedCuts_of_mass P
  obtain ⟨κR,hκR,HR⟩ := packet9RouteB_generatedOrdinary_hasSum_conservedCuts_of_mass P
  obtain ⟨κN,hκN,HN⟩ := packet9RouteB_conservedCutSum_hasSum_native_of_inputMass P
  obtain ⟨κC,hκC,HC⟩ := finiteWindowGroupedPlaneCuts_neutral_or_zero_of_weightedWords P
  obtain ⟨_,κM,_,hκM,HM⟩ := selectedPositionPlaneRetainedSubset_weightedMass_of_inputMass P
  obtain ⟨θW,ΓW,κW,hθW,hΓW,hκW,HW⟩ := selectedPositionOrdinaryWickCoefficient_mass_lt_top P
  let ks := min κ₂ (min κ₄ (min κL (min κR (min κN (min κC (min κM κW))))))
  let θ := max θ₂ (max θ₄ θW)
  let Γ := max Γ₂ (max Γ₄ ΓW)
  refine ⟨ks,lt_min hκ₂ (lt_min hκ₄ (lt_min hκL (lt_min hκR
    (lt_min hκN (lt_min hκC (lt_min hκM hκW)))))),θ,
    hθ₂.trans_le (le_max_left ..),Γ,hΓ₂.trans (le_max_left ..),?_⟩
  intro i g j κ ρ hκ hcap hρ D R hz I _ L Y U V W hd O a Z _ hOut u v Occ w row E
    hE hsmall hO hOcc hNeutral hContact hU hV hW f hf he α μ hμ
  have hR : 0 < R := by dsimp [R]; positivity
  have hΓ : 1 ≤ Γ := hΓ₂.trans (show Γ₂ ≤ Γ from le_max_left Γ₂ (max Γ₄ ΓW))
  have hρp : 0 < ρ := (mul_pos (by norm_num)
    (Real.sqrt_pos.mpr (zero_lt_one.trans_le hΓ))).trans_le hρ
  have hρ₂ : 16 * Real.sqrt Γ₂ ≤ ρ := by
    have := Real.sqrt_le_sqrt (show Γ₂ ≤ Γ from le_max_left _ _)
    linarith [Real.sqrt_nonneg Γ]
  have hρ₄ : 16 * Real.sqrt Γ₄ ≤ ρ := by
    have := Real.sqrt_le_sqrt (show Γ₄ ≤ Γ from (le_max_left _ _).trans (le_max_right Γ₂ _))
    linarith [Real.sqrt_nonneg Γ]
  have hρW : 20 * Real.sqrt ΓW ≤ ρ :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ((le_max_right Γ₄ ΓW).trans (le_max_right Γ₂ _)))
      (by norm_num)).trans hρ
  have small (t : ℝ) (ht : t ≤ θ) : ENNReal.ofReal t * E ≤ 1/2 :=
    (mul_le_mul' (ENNReal.ofReal_le_ofReal ht) le_rfl).trans hsmall
  have hk₂ : κ ≤ κ₂ := hcap.trans (min_le_left ..)
  have hk₄ : κ ≤ κ₄ := (le_min_iff.mp (le_min_iff.mp hcap).2).1
  have hkL : κ ≤ κL := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hcap).2).2).1
  have hkR : κ ≤ κR := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hcap).2).2).2).1
  have hktail : κ ≤ min κN (min κC (min κM κW)) :=
    (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hcap).2).2).2).2
  have hkN : κ ≤ κN := (le_min_iff.mp hktail).1
  have hkC : κ ≤ κC := (le_min_iff.mp (le_min_iff.mp hktail).2).1
  have hkM : κ ≤ κM := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hktail).2).2).1
  have hkW : κ ≤ κW := (le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hktail).2).2).2
  have hRatio : ‖nativeStepRatio D g j‖ ≤ 1/2 := hz.trans (by norm_num)
  have hF := packet9RouteB_groupedOrdinaryFibre_spatial_lt_top L hd Y κ ρ R hρp hR hE
  have hFout := packet9RouteB_groupedOrdinaryFibre_spatial_lt_top O hOut Z κ ρ (R/2)
    hρp (half_pos hR) hO
  have hUs := packet9RouteB_groupedOrdinaryFibre_hasSum_of_sector L hd Y U hU
  have hVs := packet9RouteB_groupedOrdinaryFibre_hasSum_of_sector O hOut Z V hV
  have hNU := finiteWindowPreparedFibre_neutral_or_zero_of_setwise D u (Y 0)
    (fun q => U q.1 0 q.2.1 q.2.2) hNeutral hU
  have massU := packet9RouteB_groupedPlaneMass_lt_top_of_setwise κ ρ R hκ.le hρp hR u
    (L.positive 0) (L.directions 0) (Y 0) (groupedWord_order_eq L hd) hE _ hU
  have hUsp (q : SectorWord 0) :=
    packet9RouteB_planeRow_spatial_lt_top _ κ ρ R hρp hR _ _ massU q
  have hIn (q : SelectedScalarInputWord) :
      (∫⁻ y, referencePlanar_steinerWeight κ (R • y) ∂(U q.1.val 0 q.2 Fin.elim0).variation) < ⊤ :=
    hUsp ⟨q.1.val,q.2,Fin.elim0⟩
  have hUmo {n : ℕ} (hn : 0 < n) (β : ReceiverLegs n) (k l : Slots n 0) :
      Integrable (fun x => ‖x k - x l‖) (U n 0 β Fin.elim0).variation := by
    let : Nonempty (Slots n 0) := ⟨.inl ⟨0,hn⟩⟩
    exact integrable_pair_norm_of_scaledSteinerMass κ R hκ.le hR _
      (hUsp ⟨n,β,Fin.elim0⟩) k l
  have massW := packet9RouteB_groupedPlaneMass_lt_top_of_setwise κ (3*ρ/4) R hκ.le
    (by positivity) hR w (fun t => t.2.1.property) _ row (fun _ => rfl) hOcc _ hW
  have hWmo {n : ℕ} (hn : 0 < n) (β : ReceiverLegs n) (k l : Slots n 0) :
      Integrable (fun x => ‖x k - x l‖) (W n 0 β Fin.elim0).variation := by
    let : Nonempty (Slots n 0) := ⟨.inl ⟨0,hn⟩⟩
    exact integrable_pair_norm_of_scaledSteinerMass κ R hκ.le hR _
      (packet9RouteB_planeRow_spatial_lt_top _ κ (3*ρ/4) R (by positivity) hR _ _ massW ⟨n,β,Fin.elim0⟩) k l
  have hYsp t := packet9RouteB_planeRow_spatial_lt_top _ κ ρ R hρp hR _ _ hE t
  have hYm (t : I 0) (k l : Slots (L.degree 0 t) 0) :
      Integrable (fun x => ‖x k - x l‖) (Y 0 t).variation := by
    letI : Nonempty (Fin (L.degree 0 t) ⊕ Fin ((0 : Fin 2).val)) := ⟨.inl ⟨0,L.positive 0 t⟩⟩
    exact integrable_pair_norm_of_scaledSteinerMass κ R hκ.le hR _ (hYsp t) k l
  have hYsq (t : I 0) (k l : Slots (L.degree 0 t) 0) :
      Integrable (fun x => ‖x k - x l‖ ^ 2) (Y 0 t).variation := by
    letI : Nonempty (Fin (L.degree 0 t) ⊕ Fin ((0 : Fin 2).val)) := ⟨.inl ⟨0,L.positive 0 t⟩⟩
    exact integrable_pair_sq_of_scaledSteinerMass κ R hκ.le hR _ (hYsp t) k l
  have hCutN := HC i g j κ hκ.le hkC U hRatio (fun q => hNU ⟨q.1.val,q.2,Fin.elim0⟩) hIn
  have hCutM (q : Σ r, FiniteWindowGroupedCutIndex r) (k l : Slots
      (finiteWindowGroupedCut q.2.1 q.2.2).degree 0) :
      Integrable (fun x => ‖x k - x l‖)
        (finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryP D g j) U q.2).variation := by
    let K := finiteWindowGroupedCut q.2.1 q.2.2
    let : Nonempty (Slots K.degree 0) := ⟨.inl ⟨0,K.degree_pos⟩⟩
    have h := (HM i g j hRatio κ hκ.le hkM K 0 (fun v => selectedPlaneDirections ∘ (q.2.1 v).2)
      (fun _ _ => selectedPlaneDirections_length_le_two _) (fun v => ⟨.inl ⟨0,(q.2.1 v).1.property.2⟩⟩)
      (noSource q.1) (fun v => U (q.2.1 v).1.val 0 (q.2.1 v).2 Fin.elim0)
      (fun _ => 1) (((q.1+1 : ℕ) : ℂ)⁻¹) (fun v => hIn (q.2.1 v))).2
    have hB := h.trans_lt (ENNReal.mul_lt_top (ENNReal.prod_lt_top (fun v _ => hIn (q.2.1 v)))
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.mul_lt_top ENNReal.coe_lt_top ENNReal.ofReal_lt_top)))
    have hsrc : (Fin.elim0 : Fin 0 → Σ _ : Fin (q.1+1), Fin 0) = noSource q.1 := Subsingleton.elim _ _
    unfold finiteWindowGroupedOrdinaryCutAt
    rw [hsrc]
    simpa only [Nat.cast_add, Nat.cast_one] using
      integrable_pair_norm_of_scaledSteinerMass κ R hκ.le hR _ hB k l
  have hWick := HW i g j hRatio κ hκ.le hkW (L.degree 0) (L.colors 0) (L.directions 0) (Y 0)
    (L.positive 0) (L.even 0) hd (ρ/2) ρ (by positivity) hρp (by linarith)
    (by linarith) (by
      have hs := Real.sq_sqrt (zero_le_one.trans hΓW)
      rw [← hs]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2)
    hE (small θW ((le_max_right θ₄ θW).trans (le_max_right θ₂ _)))
  have hNativeCutSq (q : Packet9RouteBNativeOrdinaryCut L) (k l : Slots q.2.2.val.degree 0) :
      Integrable (fun x => ‖x k - x l‖ ^ 2) (packet9RouteB_nativeOrdinaryCutRow L D g j Y q).variation := by
    let B (r : ℕ) (s : Fin (r+1) → Fin 2) :=
      Σ t : (∀ v, I (s v)),
        {K : NativePositionRetainedSubset (fun v => L.degree (s v) (t v))
          (fun v => L.colors (s v) (t v)) // 0 < K.pairs}
    let cut {r : ℕ} {s : Fin (r+1) → Fin 2} (t : B r s) : VM t.2.val.degree 0 :=
      t.2.val.coefficient (nativePositionShellGeometryP D g j) 0 (fun v => L.directions (s v) (t.1 v))
        Fin.elim0 (fun v => Y (s v) (t.1 v)) (fun _ => 1) (((r+1 : ℕ) : ℂ)⁻¹)
    have hSquare {r : ℕ} (s : Fin (r+1) → Fin 2) (hs : s = fun _ => 0)
        (t : B r s) (k l : Slots t.2.val.degree 0) :
        Integrable (fun x => ‖x k - x l‖ ^ 2) (cut t).variation := by
      subst s
      let n : NativePositionOrdinaryWickIndex (L.degree 0) (L.colors 0) := ⟨⟨r,t.1⟩,t.2⟩
      letI : Nonempty (Fin n.2.val.degree ⊕ Fin 0) := ⟨.inl ⟨0,n.2.val.degree_pos⟩⟩
      have hSp := packet9RouteB_planeRow_spatial_lt_top _ κ (ρ/2) R (half_pos hρp) hR _ _ hWick n
      have hSrc : (Fin.elim0 : Fin 0 → Σ _ : Fin (r+1), Fin 0) = noSource r := Subsingleton.elim _ _
      unfold cut
      rw [hSrc]
      exact integrable_pair_sq_of_scaledSteinerMass κ R hκ.le hR _ hSp k l
    have hs := hSquare (nativePositionTupleSector (r := q.1) 0)
      (funext nativePositionTupleSector_zero) q.2 k l
    have hsrc : nativePositionTupleSource (m := 0) (r := q.1) = Fin.elim0 :=
      funext fun k => k.elim0
    simpa only [packet9RouteB_nativeOrdinaryCutRow, hsrc, cut] using hs
  have hRead {n : ℕ} (hn : 0 < n) (γ : Fin n → Bool × Bool) (p : Slots n 0 → Plane)
      (hp : ∑ k, p k = 0) := HL i g j κ (3*ρ/4) hκ hkL (by positivity)
    hRatio U W hn γ p hp hIn hOcc hW
  have hLocal : receiverLocalAction D V Fin.elim0 α μ =
      receiverLocalAction D (prepared D g (j+1) W) Fin.elim0 α μ := by
    rcases eq_or_ne f 2 with rfl | h₂
    · have hZero := packet9RouteB_groupedNativeShellLocal_quadratic_zero L Y D g j V
        (R/2) κ (half_pos hR) hκ hOut hFout hVs α μ
      rw [hZero]
      symm
      exact H₂ i g j κ ρ hκ hk₂ hρ₂ hz L Y U W hd hCutN hCutM hNeutral hYm hYsp hE
        (small θ₂ (le_max_left ..)) hF hUs (hUmo (by decide)) (hWmo (by decide))
        (fun l => sub_eq_zero.mp (hContact (.inl l))) α μ hμ (hRead (by decide) α μ hμ)
    rcases eq_or_ne f 4 with rfl | h₄
    · exact H₄ i g j κ ρ hκ hk₄ hρ₄ hz L Y U V W hd hYsp hE
        (small θ₄ ((le_max_left θ₄ θW).trans (le_max_right θ₂ _))) hF hUs (hUmo (by decide))
        (fun γ p hp => hRead (by decide) γ p hp)
        (by
          have hh := hContact (.inr nativePositionLocalQuarticColors)
          have hz₄ : nativePositionKineticContacts D g (j+1) 0 (.inr nativePositionLocalQuarticColors) = 0 :=
            rfl
          rw [hz₄, sub_zero] at hh
          exact hh)
        (packet9RouteB_groupedNativeShellLocal_quartic L Y D g j a V (R/2) κ
          (half_pos hR) hκ hOut hFout hVs) α μ hμ
    simp [receiverLocalAction, receiverAlt, receiverLocal, planeTrimLocal, h₂, h₄]
  have hCutRem := HR i g j κ (3*ρ/4) hκ hkR (by positivity) hRatio U
    (fun q => W q.1 0 q.2.1 q.2.2) (zero_lt_two.trans_le hf) α μ hμ hIn hOcc hW
  have hCutVal : receiverAlt α μ (fun β p => receiverLeaf D (W f 0 β Fin.elim0)
      (selectedPlaneDirections ∘ β) p - receiverLocal D (selectedPlaneDirections ∘ β)
        (W f 0 β Fin.elim0) p) = receiverAction D W Fin.elim0 α μ -
          receiverLocalAction D W Fin.elim0 α μ := by
    simp only [receiverAlt, receiverAction, receiverLocalAction, ← Finset.sum_sub_distrib, ← mul_sub]
  rw [hCutVal] at hCutRem
  have hContract := (packet9RouteB_nativeContractedMass_eq L Y hd D g j κ (ρ/2) R).trans_lt hWick
  have hNative := HN i g j κ (ρ/2) hκ hkN (half_pos hρp) hz L Y U hd he (zero_lt_two.trans_le hf)
    α μ hμ hF hUs hContract (hUmo (zero_lt_two.trans_le hf)) _ hCutRem
  exact packet9RouteB_groupedNativeShellReceiver_eq_of_local_and_cutSum L Y hd D g j a V W
    he (zero_lt_two.trans_le hf) α μ hμ (R/2) κ (half_pos hR) hκ hOut hFout hVs hYsq hNativeCutSq
    (hWmo (zero_lt_two.trans_le hf)) hNative hLocal

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
