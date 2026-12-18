-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMovingContact
import TiltedIsing.Impl.Reference.PositionContactAmplitudeLimit
import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory

/-! # Signed cutoff limits of the restored contact amplitudes -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG Filter MeasureTheory Set
open scoped ENNReal Topology

/-- At fixed side length each restored contact has its signed
cutoff limit once the untrimmed row and outgoing divisor converge. -/
theorem nativePositionContactAmplitudeT_cutoff_tendsto_of_etvDist
    {α : Type*} {l : Filter α} {f : ℕ} {m : Fin 2} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m.val dirs) (hf : 0 < f)
    (β : Fin f → Bool × Bool) (lab : NativePositionLocalLabel m)
    (T R κ : ℝ) (hT : 0 < T) (hR : 0 < R) (hκ : 0 < κ)
    (U : α → VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    (V : VectorMeasure ((Fin f ⊕ Fin m.val) → ℝ × ℝ) ℂ)
    [∀ t, IsFiniteMeasure (U t).variation] [IsFiniteMeasure V.variation]
    (hUV : Tendsto (fun t => VectorMeasure.etvDist (U t) V) l (𝓝 0))
    (ζ : α → ℂ) (ζ₀ : ℂ) (hRatio : Tendsto ζ l (𝓝 ζ₀)) (hζ₀ : ζ₀ ≠ 0) :
    let : Fact (0 < T) := ⟨hT⟩
    let : Fact (0 < R*T) := ⟨mul_pos hR hT⟩
    let G := nativePositionTrimGeometryT T R hR
    Tendsto (fun t => nativePositionContactAmplitude trim G β (ζ t) (U t) lab)
      l (𝓝 (nativePositionContactAmplitude trim G β ζ₀ V lab)) := by
  intro hTp hRT G
  letI : Fact (0 < T) := hTp
  letI : Fact (0 < R*T) := hRT
  letI : Nonempty (Fin f ⊕ Fin m.val) := ⟨.inl ⟨0,hf⟩⟩
  obtain ⟨C,_,hC⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin f ⊕ Fin m.val) (R*T) κ
  have hWeighted : Tendsto (fun t => ∫⁻ x, referenceUV_torusSteinerWeight (R*T) κ (R • x)
      ∂(U t - V).variation) l (𝓝 0) := by
    have h := ENNReal.Tendsto.const_mul hUV (Or.inr (ENNReal.ofReal_ne_top : ENNReal.ofReal C ≠ ⊤))
    simp only [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
    intro t
    exact (lintegral_mono fun x => hC (R • x)).trans_eq (lintegral_const _)
  let raw (t : α) := nativePositionContactAmplitude trim G β 1 (U t) lab
  let value := nativePositionContactAmplitude trim G β 1 V lab
  have hRaw : Tendsto (fun t => raw t - value) l (𝓝 0) :=
    nativePositionContactAmplitudeT_sub_tendsto_of_weightedVariation trim β lab
      (fun _ => ⟨T,hT⟩) R κ hR hκ (fun _ => 1) 1 ENNReal.one_ne_top
      (.of_forall fun _ => by simp) U (fun _ => V) hWeighted
  have hValue : Tendsto raw l (𝓝 value) := by
    simpa only [sub_add_cancel, zero_add] using hRaw.add (tendsto_const_nhds (x := value))
  let p := nativePositionLocalWordLabels.degree m lab / 2
  have hScaled := ((hRatio.inv₀ hζ₀).pow p).mul hValue
  have hScale (t : α) := nativePositionContactAmplitude_eq_rescale trim G β (ζ t) (U t) lab
  simp_rw [hScale]
  rw [nativePositionContactAmplitude_eq_rescale trim G β ζ₀ V lab]
  exact hScaled

end TiltedIsing.Impl.Reference.Packet7R1
