-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPlanePairSuccessor
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryPreparedInduction
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedCutBridge
import TiltedIsing.Impl.Reference.SmallDiscCarry
import TiltedIsing.Impl.Reference.PositionSelectedForcingPrefix

/-! # Joint renewal of the grouped plane pair and actual auxiliary rows -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The positive-depth receiving rows of the stopped induction, with the
same plane table in the auxiliary limit and the shared-atom comparison. -/
structure StagedOrdinaryJointRowsAt
    (w : Window) (g κ κ' ρ ρplus : ℝ) (j : ℕ) (cap x : ℝ≥0∞) (q : ℕ → ℂ)
    (v pure : ∀ p : SectorWord 0, VM p.1 0) (u : ℝ → ∀ p : SectorWord 0, VM p.1 0) : Prop where
  auxiliary : StagedOrdinaryAuxiliaryState w g κ ρ ρplus j (2*(cap+cap)+x) u v
  reservedRows : ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B,
    RowsAt w g κ ρplus j B hB cap cap (u B) ∧ scalarPart (ordinary w g j B) = 0
  zero : ∀ p, p.1 = 0 → v p = 0 ∧ pure p = 0
  actualMass : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ
    (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1) v ≤ x
  pureMass : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ
    (stagedScale j) (stagedScale j) (fun p => selectedPlaneDirections ∘ p.2.1) pure ≤ x
  relevant : ∀ p : SectorWord 0, ¬ 3 ≤ p.1/2 + ordinaryJetOrder (selectedPlaneDirections ∘ p.2.1) →
    v p = VectorMeasure.dirac 0 (v p univ) ∧ v p = pure p
  neutral : ∀ p : SectorWord 0, PlaneFlavourNeutral w.D (Prod.fst ∘ p.2.1) ∨ v p = 0
  pureData : StagedOrdinaryPurePlaneData w.D q (zAt w g) j pure

/-- Earlier receiving rows can be reused when the quartic calendar is
extended past their own depth. -/
theorem StagedOrdinaryJointRowsAt.congr_quartic_prefix
    {w : Window} {g κ κ' ρ ρplus : ℝ} {j : ℕ} {cap x : ℝ≥0∞} {q q' : ℕ → ℂ}
    {v pure : ∀ p : SectorWord 0, VM p.1 0} {u : ℝ → ∀ p : SectorWord 0, VM p.1 0}
    (h : StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus j cap x q v pure u)
    (hq : ∀ k ≤ j, q k = q' k) :
    StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus j cap x q' v pure u :=
  ⟨h.auxiliary,h.reservedRows,h.zero,h.actualMass,h.pureMass,h.relevant,h.neutral,
    h.pureData.congr_quartic_prefix hq⟩

/-- A common restored atom renews the plane pair and the actual auxiliary
table on the same shell. The auxiliary output retains wordwise weighted
variation, the signed fibre identity, and the vacuum guard. -/
theorem selectedStagedJointRows_succ_of_atomPrices
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ κPlane > (0 : ℝ), ∀ (ρmin ηmax : ℝ), 0 < ηmax →
    ∃ κWork η ε : ℝ, ∃ T : ℝ≥0∞, 0 < κWork ∧ 0 < η ∧ η ≤ ηmax ∧ 0 < ε ∧ T < ⊤ ∧
      ∀ κ κ' : ℝ, 0 < κ → κ ≤ κWork → κ+η ≤ κ' → κ' ≤ κPlane → ∃ ρ₀ a : ℝ, 0 < ρ₀ ∧ 0 < a ∧
      ∀ ρ : ℝ, ρ₀ ≤ ρ → ∃ ρplus e : ℝ,
        2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus ∧ ρmin ≤ ρplus ∧ 0 < e ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g L : ℝ) (hL : 0 < L)
          (M j : ℕ) (m : ℝ) (x : ℝ≥0∞) (q : ℕ → ℂ)
          (v pure : ∀ p : SectorWord 0, VM p.1 0) (u : ℝ → ∀ p : SectorWord 0, VM p.1 0),
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
          let cap := ENNReal.ofReal (m/2)
          let t := 2*(cap+cap)+x
          let z := zAt w g
          let ζ := 1+z (j+1)
          let U := finiteWindowOrdinaryAsPlaneWords v
          let V := finiteWindowOrdinaryAsPlaneWords pure
          let atom (lab : NativePositionLocalLabel 0) :=
            (∑' p, finiteWindowGroupedPlaneOrdinaryContact w.D (z j) ζ j U lab p) -
              finiteWindowKineticContacts (z (j+1)) 0 lab
          let mass (k : ℕ) := nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ
            (stagedScale k) (stagedScale k) (fun p => selectedPlaneDirections ∘ p.2.1)
          let σ := ENNReal.ofReal ((2 : ℝ)^(-(3/4 : ℝ)))
          let labels := nativePositionLocalWordLabels
          let weight (l : NativePositionLocalLabel 0) := ENNReal.ofReal
            (nativeJetContactWeight 0 ρ (stagedScale j/2) (labels.directions 0 l))
          1 ≤ L → 0 < m → m ≤ e → x ≤ ENNReal.ofReal a → T*(6*t) ≤ 1/2 →
          (∀ k ≤ j, ‖q k‖ ≤ ε) → (∀ k ≤ j+1, ‖z k‖ ≤ 1/201) →
          StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus j cap x q v pure u →
          atom = nativePositionPrescribedQuarticContacts w.D (q (j+1)) 0 →
          (∑ l, weight l * ‖atom l‖ₑ) ≤ (1-σ)*x →
          nativeJetPlaneFamilyMass (m := 0) (labels.degree 0) κ' ρplus (stagedScale j/2)
            (stagedScale j/2) (labels.directions 0) (fun p => VectorMeasure.dirac 0 (atom p)) < cap →
          ∃ (v' pure' : ∀ p : SectorWord 0, VM p.1 0) (u' : ℝ → ∀ p : SectorWord 0, VM p.1 0),
            StagedOrdinaryJointRowsAt w g κ κ' ρ ρplus (j+1) cap x q v' pure' u' ∧
            StagedOrdinaryGroupedPlaneStep w.D (z j) ζ j U atom v' ∧
            StagedOrdinaryGroupedPlaneStep w.D (z j) ζ j V atom pure' ∧
            mass (j+1) (v'-pure') ≤ σ * mass j (v-pure) ∧
            ∀ᶠ B : ℝ in atTop, ∃ hB : 0 < B,
              StagedOrdinaryAuxiliaryStep w g B hB j (u B) (u' B) ∧
                scalarPart (step w B j (z j) (ordinary w g j B)) ≠ 0 := by
  obtain ⟨κP,ε,T,hκP,hε,hT,HP⟩ := selectedStagedPlanePair_succ_of_atomPrice P
  refine ⟨κP,hκP,?_⟩
  intro ρmin ηmax hηmax
  obtain ⟨Γ,κA,η,θ,hΓ,hκA,hη,hηcap,hθ,HA⟩ :=
    selectedAuxiliaryPrepared_succ_of_planeBudget_and_degreeFloor P ηmax hηmax ρmin
  refine ⟨κA,η,ε,max T θ,hκA,hη,hηcap,hε,max_lt_iff.mpr ⟨hT,hθ⟩,?_⟩
  intro κ κ' hκ hκWork hReserveSpatial hκPlane
  have hκle : κ ≤ κ' := (le_add_of_nonneg_right hη.le).trans hReserveSpatial
  obtain ⟨ρP,a,hρP,ha,HP⟩ := HP κ' (hκ.trans_le hκle) hκPlane
  let ρ₀ := max ρP (16*Real.sqrt Γ)
  refine ⟨ρ₀,a,hρP.trans_le (le_max_left ..),ha,?_⟩
  intro ρ hρ
  obtain ⟨ρplus,e,hReserve,hFloor,he,HA⟩ := HA κ ρ hκ
    hκWork ((le_max_right ..).trans hρ)
  refine ⟨ρplus,e,hReserve,hFloor,he,?_⟩
  intro i g L hL M j m x q v pure u w cap t z ζ U V atom mass σ labels weight
    hLlarge hm hme hx hSmall hq hz hRows hA hAP hAA
  have hxFin := hx.trans_lt ENNReal.ofReal_lt_top
  have hxt : x ≤ t := le_add_self
  have ht6 : t ≤ 6*t := by
    calc
      t = 1*t := (one_mul t).symm
      _ ≤ 6*t := mul_le_mul' (by norm_num) le_rfl
  have hSmallP := (mul_le_mul' (le_max_left T θ) (hxt.trans ht6)).trans hSmall
  have hSmallA : θ*(6*t) ≤ (2 : ℝ≥0∞)⁻¹ := by
    rw [← one_div]
    exact (mul_le_mul' (le_max_right T θ) (le_refl (6*t))).trans hSmall
  obtain ⟨v',p',hv,hp,hZero,hMassV,hMassP,hDiff,hAtoms,hNeutral,hPure⟩ :=
    HP i g L hL M j q v pure ρ x hRows.auxiliary.1 ((le_max_left ..).trans hρ) hx hSmallP hq hz
      hRows.actualMass hRows.pureMass hRows.relevant hRows.neutral hRows.pureData hA hAP
  have hzj : ‖z j‖ < 1/4 := (hz j (Nat.le_succ _)).trans_lt (by norm_num)
  have hznext := hz (j+1) le_rfl
  have hζ : ζ ≠ 0 := by
    intro h
    have he' : z (j+1) = -1 := eq_neg_of_add_eq_zero_right h
    rw [he',norm_neg,norm_one] at hznext
    norm_num at hznext
  have hDiv : ‖ζ⁻¹‖ ≤ 201/200 :=
    norm_le_of_norm_sub_one_le_smallDisc (norm_inv_one_add_sub_one_le_of_small hznext)
  let R' := stagedScale (j+1)
  have hDown (κ'' : ℝ) (hs : κ'' ≤ κ') (k : ℕ) (Y : ∀ p : SectorWord 0, VM p.1 0)
      (hz : ∀ p, p.1 = 0 → Y p = 0) (hMass : mass k Y ≤ x) :
      nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ'' ρ (stagedScale k) (stagedScale k)
        (fun p => selectedPlaneDirections ∘ p.2.1) Y ≤ x := by
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans hMass
    by_cases hp : p.1 = 0
    · simp [hz p hp]
    · have : Nonempty (Fin p.1 ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun y =>
        referencePlanar_steinerWeight_mono_parameter κ' κ'' hs (stagedScale k • y))
  have hPriceA := nativeJetPlaneFamilyMass_mono_spatial (m := 0) (labels.degree 0)
    (fun l => ⟨.inl ⟨0,labels.positive 0 l⟩⟩) hReserveSpatial ρplus (stagedScale j/2)
    (stagedScale j/2) (labels.directions 0) (fun l => VectorMeasure.dirac 0 (atom l))
  obtain ⟨u',hAux,hOut⟩ := HA m hm hme x hxFin i g L hL M j u v v'
    hLlarge hzj hζ hDiv hSmallA hRows.auxiliary hRows.reservedRows
    ((hDown _ hReserveSpatial j v (fun p hp => (hRows.zero p hp).1) hRows.actualMass).trans hxt)
    (hPriceA.trans_lt hAA) hv (fun p hp => (hZero p hp).1)
    (hDown _ hκle (j+1) v' (fun p hp => (hZero p hp).1) hMassV)
  refine ⟨v',p',u',⟨hAux,?_,hZero,hMassV,hMassP,hAtoms,hNeutral,hPure⟩,hv,hp,hDiff,?_⟩
  · exact hOut.mono fun _ ⟨hB,hR,_,_,hZ⟩ => ⟨hB,hR,hZ⟩
  · exact hOut.mono fun _ ⟨hB,_,hS,hV,_⟩ => ⟨hB,hS,hV⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
