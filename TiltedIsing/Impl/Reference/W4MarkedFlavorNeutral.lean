-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
public import TiltedIsing.Impl.Reference.W1Interface
import TiltedIsing.Impl.Reference.MarkedUVPositionBridge
import TiltedIsing.Impl.Reference.C3SeedChiralitySupport
import TiltedIsing.Impl.Reference.PositionShellContacts
import all TiltedIsing.Impl.RG.CoefficientRgReferenceFlavorSupport
import Mathlib.Tactic

/-! # Flavor neutrality of the marked flow

The marked flow `markedFlow` with one marked slot is the derivative of the ordinary flow along the
unit contact.  Its seed `markedUVRaw` is flavor neutral, because the bare pair of the unit contact
has one black and one white leg of the same chirality and because the marked UV orders vanish off
the neutral chirality sector (the fixed-period coefficients do, for any marked colour).  The
differentiated Gaussian step preserves flavor neutrality term by term, hence so does the marked
flow at every shell, given flavor neutrality of the actual input `bulk`. -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open Filter MeasureTheory Set TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.RG.Weak51 TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock
open scoped ENNReal Topology

variable {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
  {s : {v : ℝ // 0 < v}}

/-- The chirality charge of an ordered colour word, in a given colour, equals minus the
flavour charge of the corresponding label word. -/
private theorem markedSeedLabel_charge (G : AdaptedInfraredCutoffData) {f : ℕ}
    (a : Fin f → Fin 4) (w : Fin 2) :
    let α := packet7C3SeedLabelEquiv G f (referenceTorus_jetToLabel ∘ a)
    let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (w = 0)
      else !decide (w = 0)
    (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) =
      -(∑ i, referenceFlavorCharge (a i) w) := by
  intro α ω
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hPoint (b : Fin 4) (v : Fin 2) :
      let l := (packet7C3SeedLabelEquiv G f (fun _ => referenceTorus_jetToLabel b)) i
      let c := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (v = 0)
        else !decide (v = 0)
      (if l.1 = c then (if l.2 then (1 : ℤ) else -1) else 0) =
        -referenceFlavorCharge b v := by
    by_cases h : 0 < (referenceLatticeAdaptedMatrix G).det
    · fin_cases b <;> fin_cases v <;> simp [packet7C3SeedLabelEquiv, h,
        referenceTorus_jetToLabel, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor]
    · fin_cases b <;> fin_cases v <;> simp [packet7C3SeedLabelEquiv, h,
        referenceTorus_jetToLabel, referenceFlavorCharge, jetKernelOneStepFlavorCharge,
        infraredLabelFlavor]
  by_cases h : 0 < (referenceLatticeAdaptedMatrix G).det <;>
    simpa [α, ω, packet7C3SeedLabelEquiv, h] using hPoint (a i) w

private theorem markedRefNeutral_add {p : Fin 2 → ℝ × ℝ} {K L : JetKernel p}
    (hK : K.ReferenceFlavorNeutral) (hL : L.ReferenceFlavorNeutral) :
    (K.add L).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.add, hK n a x h, hL n a x h, add_zero]

private theorem markedRefNeutral_smul {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (c : ℂ)
    (hK : K.ReferenceFlavorNeutral) : (K.smul c).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.smul, hK n a x h, mul_zero]

private theorem markedRefNeutral_normalize {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} (c : ℂ)
    (hK : K.ReferenceFlavorNeutral) : (K.normalize c).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.normalize, hK n a x h, mul_zero]

private theorem markedRefNeutral_tsum {I : Type*} {p : Fin 2 → ℝ × ℝ} {K : I → JetKernel p}
    (hK : ∀ i, (K i).ReferenceFlavorNeutral) : (JetKernel.tsum K).ReferenceFlavorNeutral := by
  intro n a x h
  simp only [JetKernel.tsum, hK _ n a x h, tsum_zero]

/-- A marked read is flavor neutral when its measures vanish on every colour word with nonzero
chirality charge in some colour. -/
theorem markedUVRead_referenceFlavorNeutral_of_chiralitySupport
    (G : AdaptedInfraredCutoffData) (μ : MarkedMeasures)
    (hμ : ∀ f (α : Fin f → Bool × Bool) (ω : Bool),
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 → μ f α = 0) :
    (markedUVRead G μ).ReferenceFlavorNeutral := by
  classical
  intro n a x ha
  unfold markedUVRead
  apply JetKernel.ofRelative_support_pred (P := fun {_} a => (∑ i, referenceFlavorCharge (a i).1) = 0)
    _ _ _ _ n a x ha
  · intro m b π
    rw [show (∑ i, referenceFlavorCharge ((b ∘ π) i).1) =
      ∑ i, referenceFlavorCharge (b i).1 from
        Equiv.sum_comp π (fun i => referenceFlavorCharge (b i).1)]
  · intro m b y hb
    have he : ∃ w : Fin 2, (∑ i, referenceFlavorCharge (b i).1 w) ≠ 0 := by
      contrapose! hb
      funext w
      simpa only [Finset.sum_apply, Pi.zero_apply] using hb w
    obtain ⟨w, hw⟩ := he
    let ω := if 0 < (referenceLatticeAdaptedMatrix G).det then decide (w = 0)
      else !decide (w = 0)
    have hCharge := markedSeedLabel_charge G (fun i => (b i).1) w
    have hz : μ (m + 1) (packet7C3SeedLabelEquiv G (m + 1)
        (fun i => referenceTorus_jetToLabel (b i).1)) = 0 :=
      hμ _ _ ω (hCharge.trans_ne (neg_ne_zero.mpr hw))
    simp only [hz, VectorMeasure.map_zero, referencePlanar_sampledValue,
      VectorMeasure.integral_zero_vectorMeasure, integral_zero, mul_zero, zero_mul, tsum_zero,
      ite_self]

/-- The pair of colours of a marked contact has vanishing chirality charge in every colour. -/
theorem nativePositionLocalPairColors_chirality (c ω : Bool) :
    (∑ i, if (nativePositionLocalPairColors c i).1 = ω then
      (if (nativePositionLocalPairColors c i).2 then (1 : ℤ) else -1) else 0) = 0 := by
  rw [Fin.sum_univ_two]
  cases c <;> cases ω <;> simp [nativePositionLocalPairColors]

/-- The positive-order marked UV orders vanish on every colour word with nonzero chirality
charge in some colour: the fixed-period coefficients do, for any colour of the marked slot, and
the orders are their limits. -/
theorem markedUVOrders_succ_eq_zero_of_chirality
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ) (hf : 2 ≤ f ∧ Even f)
    (β : Fin f → Bool × Bool) (r : ℕ) (ω : Bool)
    (hβ : (∑ i, if (β i).1 = ω then (if (β i).2 then (1 : ℤ) else -1) else 0) ≠ 0) :
    markedUVOrders G w f hf.1 β (r + 1) = 0 := by
  classical
  have hlim := markedUVPositionSeed_finitePeriodCoordinate_tendsto G w f hf.1 β r
  have hconst : Tendsto (fun _ : ℕ =>
      VectorMeasure.etvDist (markedUVOrders G w f hf.1 β (r + 1)) 0) atTop (𝓝 0) := by
    refine hlim.congr fun k => ?_
    let L := referencePlanar_side k
    let _ : Fact (0 < L) := ⟨referencePlanar_side_pos k⟩
    have hside : 1 ≤ L := by
      dsimp [L, referencePlanar_side]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hz := packet7C3TopCoefficient_eq_zero_of_retainedChiralityCharge
      (r := r + 1) (q := 1) (f := f) (by omega) L (packet7InitialRadius G / 2)
      (referencePlanar_side_pos k) (packet7C3PositionScale_pos G) hside
      ⟨1, by norm_num⟩ 0 k (fun _ : Fin 1 => decide (w = 1)) β (.inr 0) ω hβ
    simp only [L] at hz ⊢
    rw [hz]
  have h0 : VectorMeasure.etvDist (markedUVOrders G w f hf.1 β (r + 1)) 0 = 0 :=
    tendsto_nhds_unique tendsto_const_nhds hconst
  exact (VectorMeasure.etvDist_eq_zero_iff _ _).mp h0

/-- The raw marked seed is flavor neutral at every coupling and for either marked colour. -/
theorem markedUVRaw_referenceFlavorNeutral (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) :
    (markedUVRaw G g w).ReferenceFlavorNeutral := by
  classical
  unfold markedUVRaw
  refine markedRefNeutral_add ?_ ?_
  · refine markedUVRead_referenceFlavorNeutral_of_chiralitySupport G _ ?_
    intro f α ω hα
    by_cases hf : f = 2
    · subst hf
      by_cases hc : α = nativePositionLocalPairColors (decide (w = 1))
      · exact absurd (by rw [hc]; exact nativePositionLocalPairColors_chirality _ ω) hα
      · simp [hc]
    · simp [hf]
  · refine markedRefNeutral_tsum fun r => ?_
    refine markedUVRead_referenceFlavorNeutral_of_chiralitySupport G _ ?_
    intro f α ω hα
    by_cases hf : 2 ≤ f ∧ Even f
    · simp only [hf, and_self, dite_true]
      unfold nativeUVMarkedMeasure
      dsimp only
      rw [markedUVOrders_succ_eq_zero_of_chirality G w f hf α r ω hα, smul_zero]
    · simp [hf]

/-- The normalized selected marked endpoint is flavor neutral. -/
theorem packet7C3SelectedMarkedUVEndpoint_referenceFlavorNeutral
    (G : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) :
    (packet7C3SelectedMarkedUVEndpoint G g w).ReferenceFlavorNeutral :=
  markedRefNeutral_smul _ (markedUVRaw_referenceFlavorNeutral G g w)

/-- The marked Gaussian step is flavor neutral term by term, given neutral inputs. -/
theorem markedTerm_referenceFlavorNeutral
    (D : AdaptedInfraredCutoffData) (g : SourceRGNormalizedShells) (k : ℕ)
    {V J : JetKernel D.shell.p} (hV : V.ReferenceFlavorNeutral) (hJ : J.ReferenceFlavorNeutral)
    (i : MarkIx (sourceRGIntegration D g) k) :
    (markedTerm (sourceRGIntegration D g) k V J i).ReferenceFlavorNeutral := by
  cases i with
  | inl a =>
    exact JetKernel.oneStepColorContraction_referenceFlavorNeutral D (g k)
      (JetKernelOneStepCanonicalSelfIndex.datum a) (fun _ => J) (fun _ => hJ)
  | inr z =>
    obtain ⟨t, a, i⟩ := z
    exact markedRefNeutral_smul _ (JetKernel.oneStepColorContraction_referenceFlavorNeutral D (g k)
      a (fun v => if v = i then J else V) (fun v => by split_ifs <;> assumption))

/-- **Flavor neutrality of the marked flow at every shell.**  If the seed and the actual input
`bulk` are flavor neutral, so is the marked flow, at every shell and every coupling. -/
theorem markedFlow_referenceFlavorNeutral
    (G : AdaptedInfraredCutoffData) (ν : ℂ → OrdinaryEndpoint)
    (S : ℂ → ℤˣ → JetKernel G.shell.p) (g : ℂ) (w : ℤˣ)
    (hS : (S g w).ReferenceFlavorNeutral)
    (hB : ∀ k, (bulk G ν g k).ReferenceFlavorNeutral) (k : ℕ) :
    (markedFlow G ν S g w k).ReferenceFlavorNeutral := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    refine markedRefNeutral_add (markedRefNeutral_normalize _ ih)
      (markedRefNeutral_tsum fun i => ?_)
    exact markedTerm_referenceFlavorNeutral G _ k (hB k) (markedRefNeutral_normalize _ ih) i

/-- **Marked flavor neutrality at the selected data.**  The marked flow with seed `markedUVRaw`
over the actual physical input of the selected endpoint conserves each flavor at every shell, every
coupling and either marked colour. -/
theorem markedFlow_selected_referenceFlavorNeutral
    (P : VacuumPacketOneMember W support s b)
    (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (w : ℤˣ) (k : ℕ) :
    (markedFlow (packet7C3SelectedChart P i) (selectedOrdinaryUVEndpoint P i)
      (markedUVRaw (packet7C3SelectedChart P i)) g w k).ReferenceFlavorNeutral := by
  let G := packet7C3SelectedChart P i
  exact markedFlow_referenceFlavorNeutral G (selectedOrdinaryUVEndpoint P i) _ g w
    (markedUVRaw_referenceFlavorNeutral G g w)
    (bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g) k

end TiltedIsing.Impl.Reference.Packet7R1
