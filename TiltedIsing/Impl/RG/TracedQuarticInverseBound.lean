-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3NativeRun

/-! # Transferring the selected quartic inverse bound to the stopped reference -/

public section

open Filter Set TiltedIsing.Impl.Reference
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

/-- The real quartic limits agree on the intersection of their intervals. The
forward map on the larger interval identifies the two preimages of a quartic. -/
theorem packet8_quartic_preimages_eq_of_common_trajectory
    (D : AdaptedInfraredCutoffData) {r₁ r₂ g₁ g₂ : ℝ} {f₁ f₂ : ℝ → ℝ}
    (h₁ : |g₁| < r₁) (h₂ : |g₂| < r₂) (hValue : f₁ g₁ = f₂ g₂)
    (hinj₁ : InjOn f₁ (Ioo (-r₁) r₁)) (hinj₂ : InjOn f₂ (Ioo (-r₂) r₂))
    (hLimit₁ : ∀ g, |g| < r₁ →
      Tendsto (packet7C3Quartic D g) atTop (𝓝 (f₁ g : ℂ)))
    (hLimit₂ : ∀ g, |g| < r₂ →
      Tendsto (packet7C3Quartic D g) atTop (𝓝 (f₂ g : ℂ))) :
    g₁ = g₂ := by
  have hAgree (g : ℝ) (hg₁ : |g| < r₁) (hg₂ : |g| < r₂) : f₁ g = f₂ g :=
    Complex.ofReal_injective (tendsto_nhds_unique (hLimit₁ g hg₁) (hLimit₂ g hg₂))
  rcases le_total r₁ r₂ with h | h
  · have h₁' := h₁.trans_le h
    exact hinj₂ (abs_lt.mp h₁') (abs_lt.mp h₂) ((hAgree g₁ h₁ h₁').symm.trans hValue)
  · have h₂' := h₂.trans_le h
    exact hinj₁ (abs_lt.mp h₁) (abs_lt.mp h₂') (hValue.trans (hAgree g₂ h₂' h₂).symm)

/-- One linear bound and one quartic interval serve every stopped reference
that reads the selected quartic trajectory through an injective forward map. -/
theorem packet8_quartic_preimage_le_of_selectedCoupling {ι : Type*}
    {D : ι → AdaptedInfraredCutoffData} (hSelect : Packet7C3NativeCouplingSelection D) :
    ∃ B σ : ℝ, 0 < B ∧ 0 < σ ∧ ∀ (i : ι) {r g ell : ℝ} {f : ℝ → ℝ},
      |ell| < σ → |g| < r → f g = ell →
      InjOn f (Ioo (-r) r) →
      (∀ u, |u| < r → Tendsto (packet7C3Quartic (D i) u) atTop (𝓝 (f u : ℂ))) →
      |g| ≤ B * |ell| := by
  obtain ⟨r₀, σ, B, _, hσ, hB, hChart⟩ := hSelect
  refine ⟨B, σ, hB, hσ, ?_⟩
  intro i r g ell f hell hg hValue hinj hLimit
  obtain ⟨F, G, _, _, hFinj, hF, hG⟩ := hChart i
  obtain ⟨hGmem, hGbound, hGvalue, _⟩ := hG ell hell
  have heq := packet8_quartic_preimages_eq_of_common_trajectory (D i) hg hGmem
    (hValue.trans hGvalue.symm) hinj hFinj hLimit (fun u hu => (hF u hu).2.2)
  rw [heq]
  exact hGbound

end TiltedIsing.Impl.RG.Weak51
