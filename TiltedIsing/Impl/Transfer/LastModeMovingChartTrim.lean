-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFGridResummation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation

/-! # Taylor subtraction on the active shifted torus grid -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem lastMode_gridWordSum_restrict
    {M : Type*} [Fintype M] {d n : ℕ} (active : M → Prop) [DecidablePred active]
    (ψ : M → GeneratorSpace d) (hψ : ∀ m, ¬ active m → ψ m = 0)
    (f : (Fin n → M) → ℂ) :
    (∑ a : Fin n → M, f a • ExteriorAlgebra.ιMulti ℂ n (ψ ∘ a)) =
      ∑ a : Fin n → {m // active m},
        f (Subtype.val ∘ a) • ExteriorAlgebra.ιMulti ℂ n (ψ ∘ Subtype.val ∘ a) := by
  classical
  let term (a : Fin n → M) := f a • ExteriorAlgebra.ιMulti ℂ n (ψ ∘ a)
  let good (a : Fin n → M) := ∀ i, active (a i)
  have hz (a : Fin n → M) (ha : ¬ good a) : term a = 0 := by
    obtain ⟨i, hi⟩ := not_forall.mp ha
    have h := (ExteriorAlgebra.ιMulti ℂ n).map_coord_zero i
      (show (ψ ∘ a) i = 0 from hψ (a i) hi)
    exact smul_eq_zero_of_right _ h
  change ∑ a, term a = ∑ a : Fin n → {m // active m}, term (Subtype.val ∘ a)
  rw [← Finset.sum_filter_of_ne (p := good) (fun a _ ha => Classical.byContradiction (fun h => ha (hz a h)))]
  symm
  refine Finset.sum_bij (fun a _ => Subtype.val ∘ a) ?_ ?_ ?_ ?_
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (a i).property⟩
  · intro a _ b _ h
    exact funext fun i => Subtype.ext (congrFun h i)
  · intro b hb
    exact ⟨fun i => ⟨b i, (Finset.mem_filter.mp hb).2 i⟩, Finset.mem_univ _, rfl⟩
  · intros
    rfl

/-- The periodized trim gives the exact local subtraction after projection
to the adapted modes of the shifted torus grid (§5.4.1 [`sec:infrared-scales`]).
The projection may set inactive grid generators to zero in the full algebra. -/
theorem lastMode_gridChart_F54_trim_of_activeProjection
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (D : AdaptedInfraredCutoffData) (k : ℕ) (W : RenormalizedQuasiparticleInteraction)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    {d : ℕ} (grid : Fin d ≃ FiniteVolumeBBFGrid Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
    (hP : ∀ (a : Fin 4) (χ : AddChar Q[Γ] ℂ),
      ¬ momentumNorm (D.A (finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a, χ))) ≤
        2 * infraredScale D.shell k →
      P (finiteVolumeBBFGridField Γ grid a χ) = 0)
    (hball : ∀ q : ℝ × ℝ, momentumNorm (D.A q) ≤ 2 * infraredScale D.shell k →
      momentumNorm q ≤ W.radius)
    (hR : W.radius ≤ jetEnlargedSamplingRadius D k)
    {κ ρ s : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (K : JetKernel W.fermiPoint) (hK : K.FiniteAt κ ρ s)
    (htrim : letI : JetSamplingKernel := jetF54SamplingKernel D
      (K.trim D.shell k).FiniteAt κ ρ s) :
    letI : JetSamplingKernel := jetF54SamplingKernel D
    let phase (a : Fin 4) : AddChar Γ ℂ :=
      ((if a.val % 2 = 0 then (τ (infraredLabelFlavor a))⁻¹ else
        τ (infraredLabelFlavor a))).compAddMonoidHom Γ.subtype
    let U := (K.trim D.shell k).periodizedChart Γ (fun _ a i => phase (a i.succ).1)
      (fun _ a i γ => by
        dsimp only [phase, AddChar.compAddMonoidHom_apply]
        split_ifs
        · rw [AddChar.inv_apply', norm_inv, hτ, inv_one]
        · exact hτ _ _)
      κ ρ s hκ.le hρ hs htrim
    let M := Fin 4 × AddChar Q[Γ] ℂ
    let q (m : M) := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor m.1, m.2)
    let S := {m : M // momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k}
    let ψ (m : S) := P (finiteVolumeBBFGridField Γ grid m.val.1 m.val.2)
    let weight (n : ℕ) := (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ)
    ExteriorAlgebra.map P (finiteVolumeBBFGridChartPolynomial Γ W.fermiPoint τ grid κ ρ s U) =
      jetFiniteModePolynomial (fun m : S => m.val.1) (fun m : S => q m.val) ψ weight K -
        jetFiniteModePolynomial (fun m : S => m.val.1) (fun m : S => q m.val) ψ weight
          (JetKernel.localize W.fermiPoint (infraredScale D.shell k)
            (K.localReadout (infraredScale D.shell k))) := by
  classical
  letI : JetSamplingKernel := jetF54SamplingKernel D
  intro phase U M q S ψ weight
  let α (m : M) := m.1
  let v (m : M) := P (finiteVolumeBBFGridField Γ grid m.1 m.2)
  let active (m : M) := momentumNorm (D.A (q m)) ≤ 2 * infraredScale D.shell k
  let rows (n : ℕ) (a : Fin (n + 2) → JetLeg) :=
    (K.trim D.shell k).periodizedRelativeRow Γ (n + 1) a (fun i => phase (a i.succ).1)
  have hrow : finiteVolumeJetChartDecode Γ κ ρ s U = rows :=
    ((K.trim D.shell k).periodizedChart_norm_le Γ _ _ κ ρ s hκ.le hρ hs htrim).1
  have hchar (m : S) :
      (finiteVolumeJetChargeCharacter m.val.1 (q m.val)).compAddMonoidHom Γ.subtype =
        phase m.val.1 := by
    ext γ
    have h := finiteVolumeJetChargeCharacter_grid_period Γ (τ (infraredLabelFlavor m.val.1))
      (hτ _) m.val.2 m.val.1 γ
    dsimp only [phase, AddChar.compAddMonoidHom_apply]
    split_ifs with ha
    · rw [AddChar.inv_apply']
      exact h.trans (ite_eq_left ha)
    · exact h.trans (ite_eq_right ha)
  have hrestrict : ExteriorAlgebra.map P
      (finiteVolumeBBFGridChartPolynomial Γ W.fermiPoint τ grid κ ρ s U) =
      finiteVolumeJetRowPolynomial Γ W.fermiPoint (fun m : S => m.val.1)
        (fun m : S => q m.val) ψ weight rows := by
    unfold finiteVolumeBBFGridChartPolynomial
    rw [hrow]
    simp only [finiteVolumeJetRowPolynomial, map_sum]
    apply Finset.sum_congr rfl
    intro n _
    let f (a : Fin (n + 2) → M) :=
      if InfraredReciprocalMomentum (∑ i, infraredPhysicalMomenta W.fermiPoint (α ∘ a) (q ∘ a) i)
      then weight n * finiteVolumeJetRowSymbol Γ rows n (α ∘ a) (q ∘ a)
      else 0
    have hF := lastMode_gridWordSum_restrict active v (fun m => hP m.1 m.2) f
    convert hF using 1
    · apply Finset.sum_congr rfl
      intro a _
      dsimp only [f, α, q, v, weight]
      split_ifs
      · rw [map_smul, ExteriorAlgebra.map_apply_ιMulti]
        rfl
      · rw [map_zero, zero_smul]
    · apply Finset.sum_congr rfl
      intro a _
      let b : Fin (n + 2) → M := Subtype.val ∘ a
      let c := InfraredReciprocalMomentum
        (∑ i, infraredPhysicalMomenta W.fermiPoint (α ∘ b) (q ∘ b) i)
      let z := weight n * finiteVolumeJetRowSymbol Γ rows n (α ∘ b) (q ∘ b)
      let Y := ExteriorAlgebra.ιMulti ℂ (n + 2) (v ∘ b)
      change (if c then z • Y else 0) = (if c then z else 0) • Y
      split_ifs <;> simp only [zero_smul]
  rw [hrestrict]
  exact finiteVolumeJetRowPolynomial_F54_trim Γ D k W _ _ ψ weight phase hchar
    (fun m => m.property) hball hR hκ hρ hs K hK htrim

end TiltedIsing.Impl.Transfer
