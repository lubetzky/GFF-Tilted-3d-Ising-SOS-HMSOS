-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldReceivingAlternation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVPinnedFieldReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldNativeJetVertexWindow
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChart
import Mathlib.Tactic

/-! # The alternation and the chart factorial

The pinned coefficient of the alternated receiving fibre carries the exterior factorial `d!`
(`physicalT3UVPinSiteCoefficient`) and the chart weight carries `1/d!`; the alternation is the
average `(1/d!) ∑_σ sign σ c(z ∘ σ)`. Hence the weighted `ℓ¹` mass of the pinned chart coefficients of
degree `d = n + 2` is the weighted `ℓ¹` mass over the receiving words whose first position is the
origin of the alternated fibre, and the average over the `d!` receiving orderings is at most the
largest of the `d` masses with the origin at a prescribed receiving slot. No factorial survives. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Grassmann Lozenge Transfer Weak51

/-- The alternated fibre is dominated by the average of the moduli of the permuted fibres. -/
theorem uvAlternating_norm_le {A : Type*} {d : ℕ} (c : (Fin d → A) → ℂ) (z : Fin d → A) :
    ‖physicalT3UVFieldAlternatingImageFibre c z‖ ≤
      ((d.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), ‖c (z ∘ σ)‖ := by
  unfold physicalT3UVFieldAlternatingImageFibre
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_))
    (by positivity)
  rw [norm_mul]
  have : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [this, one_mul]

/-- Reindexing the receiving words by a permutation permutes the receiving slot carrying the
origin. -/
theorem uvPerm_pinned_sum {J Q : Type*} [Fintype J] [Fintype Q] [Zero Q] [DecidableEq Q] {d : ℕ}
    (φ : (Fin d → J × Q) → ℝ) (hφ : ∀ (σ : Equiv.Perm (Fin d)) z, φ (z ∘ σ) = φ z)
    (c : (Fin d → J × Q) → ℂ) (σ : Equiv.Perm (Fin d)) (i : Fin d) :
    (∑ z : Fin d → J × Q, if (z i).2 = 0 then φ z * ‖c (z ∘ σ)‖ else 0) =
      ∑ y : Fin d → J × Q, if (y (σ.symm i)).2 = 0 then φ y * ‖c y‖ else 0 := by
  let e : (Fin d → J × Q) ≃ (Fin d → J × Q) := Equiv.arrowCongr σ.symm (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ fun z => ?_
  have h1 : e z = z ∘ σ := rfl
  have h2 : (z ∘ σ) (σ.symm i) = z i := by simp
  rw [h1, h2, hφ σ z]

/-- The average of the pinned masses over the receiving orderings is at most their maximum. -/
theorem uvAlternating_pinned_sum_le {J Q : Type*} [Fintype J] [Fintype Q] [Zero Q] [DecidableEq Q]
    {d : ℕ}
    (hd : 0 < d) (φ : (Fin d → J × Q) → ℝ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφ : ∀ (σ : Equiv.Perm (Fin d)) z, φ (z ∘ σ) = φ z)
    (c : (Fin d → J × Q) → ℂ) {B : ℝ}
    (hB : ∀ i : Fin d, (∑ z : Fin d → J × Q, if (z i).2 = 0 then φ z * ‖c z‖ else 0) ≤ B) :
    (∑ z : Fin d → J × Q, if (z ⟨0, hd⟩).2 = 0 then
        φ z * ‖physicalT3UVFieldAlternatingImageFibre c z‖ else 0) ≤ B := by
  have hf : (0 : ℝ) < d.factorial := by positivity
  calc (∑ z : Fin d → J × Q, if (z ⟨0, hd⟩).2 = 0 then
        φ z * ‖physicalT3UVFieldAlternatingImageFibre c z‖ else 0)
      ≤ ∑ z : Fin d → J × Q, if (z ⟨0, hd⟩).2 = 0 then
        φ z * (((d.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), ‖c (z ∘ σ)‖) else 0 := by
        refine Finset.sum_le_sum fun z _ => ?_
        split_ifs
        · exact mul_le_mul_of_nonneg_left (uvAlternating_norm_le c z) (hφ0 z)
        · exact le_rfl
    _ = ((d.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), ∑ z : Fin d → J × Q,
          if (z ⟨0, hd⟩).2 = 0 then φ z * ‖c (z ∘ σ)‖ else 0 := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs
        · rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          ring
        · simp
    _ ≤ ((d.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin d), B := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ?_) (by positivity)
        rw [uvPerm_pinned_sum φ hφ c σ ⟨0, hd⟩]
        exact hB _
    _ = B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
        field_simp

/-- Splitting the receiving words with the origin at the first slot into the jet word and the
relative positions of the remaining slots. -/
theorem uvOrigin_sum_eq {J Q : Type*} [Fintype J] [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (n : ℕ)
    (F : (Fin (n + 2) → J × Q) → ℝ) :
    (∑ z : Fin (n + 2) → J × Q, if (z 0).2 = 0 then F z else 0) =
      ∑ α : Fin (n + 2) → J, ∑ q : Fin (n + 1) → Q,
        F (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → Q) i)) := by
  let e : (Fin (n + 2) → J) × (Fin (n + 2) → Q) ≃ (Fin (n + 2) → J × Q) :=
    { toFun := fun p i => (p.1 i, p.2 i)
      invFun := fun z => (fun i => (z i).1, fun i => (z i).2)
      left_inv := fun p => rfl
      right_inv := fun z => rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => ?_
  let g : Q × (Fin (n + 1) → Q) ≃ (Fin (n + 2) → Q) := Fin.consEquiv (fun _ => Q)
  rw [← Equiv.sum_comp g, Fintype.sum_prod_type]
  have hg : ∀ (a : Q) (q : Fin (n + 1) → Q), g (a, q) = Fin.cons a q := fun a q => rfl
  simp only [hg, e, Equiv.coe_fn_mk, Fin.cons_zero]
  simp [Finset.sum_ite_eq']

/-- The chart weights are symmetric in the receiving slots. -/
theorem uvJetDiameter_comp_perm (Γ : AddSubgroup (ℤ × ℤ)) {d : ℕ} (x : Fin d → (ℤ × ℤ) ⧸ Γ)
    (σ : Equiv.Perm (Fin d)) :
    finiteVolumeJetDiameter Γ (x ∘ σ) = finiteVolumeJetDiameter Γ x := by
  unfold finiteVolumeJetDiameter
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun ij _ => ?_
    exact Finset.le_sup (f := fun ij : Fin d × Fin d =>
      Real.toNNReal (finiteVolumeJetDistance Γ (x ij.1 - x ij.2)))
      (Finset.mem_univ (σ ij.1, σ ij.2))
  · refine Finset.sup_le fun ij _ => ?_
    have := Finset.le_sup (f := fun ij : Fin d × Fin d =>
      Real.toNNReal (finiteVolumeJetDistance Γ ((x ∘ σ) ij.1 - (x ∘ σ) ij.2)))
      (Finset.mem_univ (σ.symm ij.1, σ.symm ij.2))
    simpa using this

/-- The weight of a receiving word in the chart sum: derivative powers and the diameter exponential. -/
@[expose] noncomputable def uvChartWordWeight (Γ : AddSubgroup (ℤ × ℤ)) (κ s : ℝ) {d : ℕ}
    (z : Fin d → JetLeg × ((ℤ × ℤ) ⧸ Γ)) : ℝ :=
  s ^ jetWordOrder (fun i => (z i).1) *
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (fun i => (z i).2)))

theorem uvChartWordWeight_nonneg (Γ : AddSubgroup (ℤ × ℤ)) {κ s : ℝ} (hs : 0 ≤ s) {d : ℕ}
    (z : Fin d → JetLeg × ((ℤ × ℤ) ⧸ Γ)) : 0 ≤ uvChartWordWeight Γ κ s z := by
  unfold uvChartWordWeight
  positivity

theorem uvChartWordWeight_comp_perm (Γ : AddSubgroup (ℤ × ℤ)) (κ s : ℝ) {d : ℕ}
    (σ : Equiv.Perm (Fin d)) (z : Fin d → JetLeg × ((ℤ × ℤ) ⧸ Γ)) :
    uvChartWordWeight Γ κ s (z ∘ σ) = uvChartWordWeight Γ κ s z := by
  unfold uvChartWordWeight
  have h1 : jetWordOrder (fun i => (z (σ i)).1) = jetWordOrder (fun i => (z i).1) :=
    Equiv.sum_comp σ (fun i => ((z i).1).2.order)
  have h2 : finiteVolumeJetDiameter Γ (fun i => (z (σ i)).2) =
      finiteVolumeJetDiameter Γ (fun i => (z i).2) :=
    uvJetDiameter_comp_perm Γ (fun i => (z i).2) σ
  show s ^ jetWordOrder (fun i => (z (σ i)).1) *
    Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (fun i => (z (σ i)).2))) = _
  rw [h1, h2]

/-- The chart weighted `ℓ¹` mass of the pinned coefficients of degree `n + 2` of an alternated
receiving fibre is `ρ^(n+2) s^((n+2)/2 - 2)` times the largest weighted mass of the unaltered
fibre over the receiving words with the origin at a prescribed slot: the factorial of the pinned
coefficient cancels the factorial of the chart weight, and the alternation averages the `d!`
orderings. -/
theorem uvPinnedWindow_chartMass_le {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (hτ : ∀ w x, ‖G.flavorTwist D w x‖ = 1) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s)
    (W : (d : ℕ) → (Fin d → JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)) → ℂ)
    (n : ℕ) {B : ℝ}
    (hB : ∀ i : Fin (n + 2),
      (∑ z : Fin (n + 2) → JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T),
        if (z i).2 = 0 then
          uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z * ‖W (n + 2) z‖ else 0) ≤ B) :
    (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
      finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice T) κ ρ s ⟨n, α, q⟩ *
        ‖physicalT3UVPinSiteCoefficient G D
          (fun j => physicalT3UVFieldAlternatingImageFibre (W (j.1 + 2))
            (fun i => (j.2.1 i, (Fin.cons 0 j.2.2 : Fin (j.1 + 2) → _) i))) ⟨n, α, q⟩‖) ≤
      ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) * B := by
  have hf : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  have hgauge (α : Fin (n + 2) → JetLeg) (q : Fin (n + 1) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) :
      ‖∏ j : Fin (n + 1), finiteVolumeBBFLegGauge (torusFirstStepModePeriodLattice T)
        (G.flavorTwist D) (α j.succ).1 (q j)‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun j _ => finiteVolumeBBFLegGauge_norm _ _ hτ _ _
  have hterm (α : Fin (n + 2) → JetLeg)
      (q : Fin (n + 1) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) :
      finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice T) κ ρ s ⟨n, α, q⟩ *
        ‖physicalT3UVPinSiteCoefficient G D
          (fun j => physicalT3UVFieldAlternatingImageFibre (W (j.1 + 2))
            (fun i => (j.2.1 i, (Fin.cons 0 j.2.2 : Fin (j.1 + 2) → _) i))) ⟨n, α, q⟩‖ =
      (ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2)) *
        (uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s
            (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → _) i)) *
          ‖physicalT3UVFieldAlternatingImageFibre (W (n + 2))
            (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → _) i))‖) := by
    unfold physicalT3UVPinSiteCoefficient finiteVolumeJetChartWeight uvChartWordWeight
    simp only [norm_div, norm_mul, Complex.norm_natCast]
    rw [hgauge α q, div_one]
    push_cast
    field_simp
  simp only [hterm]
  set c₀ : ℝ := ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) with hc₀
  have hc₀0 : 0 ≤ c₀ := by rw [hc₀]; positivity
  calc (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
        c₀ * (uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s
            (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → _) i)) *
          ‖physicalT3UVFieldAlternatingImageFibre (W (n + 2))
            (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → _) i))‖))
      = c₀ * ∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
        (uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s
            (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → _) i)) *
          ‖physicalT3UVFieldAlternatingImageFibre (W (n + 2))
            (fun i => (α i, (Fin.cons 0 q : Fin (n + 2) → _) i))‖) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun α _ => by rw [Finset.mul_sum]
    _ = c₀ * ∑ z : Fin (n + 2) → JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T),
          if (z 0).2 = 0 then uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z *
            ‖physicalT3UVFieldAlternatingImageFibre (W (n + 2)) z‖ else 0 := by
        exact congrArg (c₀ * ·) (uvOrigin_sum_eq n (fun z =>
          uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z *
          ‖physicalT3UVFieldAlternatingImageFibre (W (n + 2)) z‖)).symm
    _ ≤ c₀ * B := by
        refine mul_le_mul_of_nonneg_left ?_ hc₀0
        exact uvAlternating_pinned_sum_le (Nat.succ_pos _)
          (uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s)
          (fun z => uvChartWordWeight_nonneg _ hs.le z)
          (fun σ z => uvChartWordWeight_comp_perm _ κ s σ z) (W (n + 2)) hB

/-- The statement of `uvPinnedWindow_chartMass_le` for the pinned native window of order `k + 1`:
the weighted chart mass of its coefficients of degree `n + 2` is `ρ^(n+2) s^((n+2)/2 - 2)` times the
largest mass over the receiving words of the history window with the origin at a prescribed slot. -/
theorem uvPinnedNativeWindow_chartMass_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T))
    (cut : TorusFirstStepCutoff) (r : ℝ) (U : Finset (UVNativeFieldEndpoint T))
    (hτ : ∀ w x, ‖G.flavorTwist (physicalNativeShellChart (movingNativeChart O)) w x‖ = 1)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (k n : ℕ) {B : ℝ}
    (hB : ∀ i : Fin (n + 2),
      (∑ z : Fin (n + 2) → JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T),
        if (z i).2 = 0 then
          uvChartWordWeight (torusFirstStepModePeriodLattice T) κ s z *
            ‖physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k (n + 2) U
              (fun i => (z i).1) (fun i => (z i).2)‖ else 0) ≤ B) :
    (∑ α : Fin (n + 2) → JetLeg, ∑ q : Fin (n + 1) → (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
      finiteVolumeJetChartWeight (torusFirstStepModePeriodLattice T) κ ρ s ⟨n, α, q⟩ *
        ‖physicalT3UVPinnedNativeJetVertexWindow F β ξ hT G frame O ix cut r U (k + 1)
          ⟨n, α, q⟩‖) ≤ ρ ^ (n + 2) * s ^ (((n + 2 : ℕ) : ℝ) / 2 - 2) * B :=
  uvPinnedWindow_chartMass_le G (physicalNativeShellChart (movingNativeChart O)) hτ κ ρ s hρ hs
    (fun d z => physicalT3UVNativeJetHistoryVertexWindow F β ξ hT G frame O ix cut r k d U
      (fun i => (z i).1) (fun i => (z i).2)) n hB

/-- The flavour twist of a sampled physical grid takes unimodular values. -/
theorem uvFlavorTwist_norm_eq_one {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (D : AdaptedInfraredCutoffData) (w : Fin 2) (x : ℤ × ℤ) : ‖G.flavorTwist D w x‖ = 1 := by
  unfold CoefficientRgSampledPhysicalGrid.flavorTwist
  exact finiteVolumeBBFFlavorTwist_norm_eq_one D.shell.p
    (torusFirstStepOrientationCharacter G.twist)⁻¹
    (fun x => by simp [torusFirstStepOrientationCharacter_norm]) w x

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
