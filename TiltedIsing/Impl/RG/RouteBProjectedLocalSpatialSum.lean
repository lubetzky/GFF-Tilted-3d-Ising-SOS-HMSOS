-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5LocalSource

/-! # Spatial summation of a local source insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- A tested local insertion has one spatial support point. -/
theorem routeB_sourceLocal_spatial_hasSum
    (e : CoefficientRgEdge) (c : Fin 2 → Fin 2 → ℂ)
    (a : Fin 2 → JetLeg) (f : (Fin 2 → Pt) → ℂ) :
    HasSum (fun x => sourceLocal e c 2 a x * f x)
      (sourceLocal e c 2 a (fun _ => anchor e) * f (fun _ => anchor e)) := by
  classical
  let x₀ : Fin 2 → Pt := fun _ => anchor e
  refine (hasSum_ite_eq x₀ (sourceLocal e c 2 a x₀ * f x₀)).congr_fun ?_
  intro x
  by_cases hx : x = x₀
  · subst x
    simp
  · have hz : sourceLocal e c 2 a x = 0 :=
      item5_sourceLocal_eq_zero_of_unsupported e c a x (by
        rintro ⟨_, h⟩
        exact hx h)
    simp [hx, hz]

/-- Absolute spatial summability is inherited from the anchor row. -/
theorem routeB_sourceLocal_absolute_exchange
    {ι : Type*} (e : ι → CoefficientRgEdge)
    (c : ι → Fin 2 → Fin 2 → ℂ) (a : Fin 2 → JetLeg)
    (f : ι → (Fin 2 → Pt) → ℂ)
    (h : Summable (fun z => ‖sourceLocal (e z) (c z) 2 a
      (fun _ => anchor (e z)) * f z (fun _ => anchor (e z))‖)) :
    Summable (fun p : ι × (Fin 2 → Pt) =>
      ‖sourceLocal (e p.1) (c p.1) 2 a p.2 * f p.1 p.2‖) := by
  classical
  apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
  have hs (z : ι) : HasSum (fun x => ‖sourceLocal (e z) (c z) 2 a x * f z x‖)
      ‖sourceLocal (e z) (c z) 2 a (fun _ => anchor (e z)) *
        f z (fun _ => anchor (e z))‖ := by
    let x₀ : Fin 2 → Pt := fun _ => anchor (e z)
    refine (hasSum_ite_eq x₀ _).congr_fun ?_
    intro x
    by_cases hx : x = x₀
    · subst x
      simp [x₀]
    · have hz : sourceLocal (e z) (c z) 2 a x = 0 :=
        item5_sourceLocal_eq_zero_of_unsupported (e z) (c z) a x (by
          rintro ⟨_, heq⟩
          exact hx heq)
      simp [hx, hz]
  refine ⟨fun z => (hs z).summable, ?_⟩
  simpa only [(hs _).tsum_eq] using h

end TiltedIsing.Impl.RG.Packet3
