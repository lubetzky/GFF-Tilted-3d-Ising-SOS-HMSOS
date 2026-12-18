-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceGridPeriodization
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVFieldZeroOrder

/-! # Pair the rooted planar series with the sampled grid -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge Weak51
open scoped Classical

/-- Reassemble the twisted image fibres of a jointly absolutely summable
pinned root family against the same charged grid characters. The output
has one plane displacement per nonroot leg and the original root sum. -/
theorem physicalT3_uvPlanarPinnedRootImages_pairing
    {ι I : Type*} [Fintype ι] (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (χ : ι → AddChar Pt ℂ) (hχ : ∀ j x, ‖χ j x‖ = 1)
    (τ : ι → AddChar Γ ℂ) (hτ : ∀ j, (χ j).compAddMonoidHom Γ.subtype = τ j)
    (f : (ι → Pt) → I → ℂ) (hf : Summable (fun u : (ι → Pt) × I => ‖f u.1 u.2‖)) :
    (∑ q : ι → Pt ⧸ Γ,
      (∑' u : (ι → Γ) × I, (∏ j, τ j (u.1 j)) *
          f (finiteVolumeRelativeImageEquiv Γ ι (q,u.1)) u.2) *
        (∏ j, χ j (infraredTorusImageEquiv Γ (q j, 0)))) =
    ∑' u : (ι → Pt) × I, (∏ j, χ j (u.1 j)) * f u.1 u.2 := by
  let c (x : ι → Pt) := ∑' i, f x i
  let e := finiteVolumeRelativeImageEquiv Γ ι
  have hc : Summable (fun x => ‖c x‖) := hf.prod.of_nonneg_of_le
    (fun _ => norm_nonneg _) (fun x => norm_tsum_le_tsum_norm (hf.prod_factor x))
  have hPhase (γ : ι → Γ) : ‖∏ j, τ j (γ j)‖ = 1 := by
    simp only [← hτ, AddChar.compAddMonoidHom_apply, norm_prod, hχ, Finset.prod_const_one]
  have hWave (x : ι → Pt) : ‖∏ j, χ j (x j)‖ = 1 := by
    simp only [norm_prod, hχ, Finset.prod_const_one]
  have hImages (q : ι → Pt ⧸ Γ) :
      (∑' u : (ι → Γ) × I, (∏ j, τ j (u.1 j)) * f (e (q,u.1)) u.2) =
        finiteVolumeRelativePeriodization Γ τ c q := by
    let b (u : (ι → Γ) × I) := (e (q,u.1),u.2)
    have hb : Function.Injective b := by
      intro u v h
      refine Prod.ext ?_ (congrArg (fun x : (ι → Pt) × I => x.2) h)
      exact congrArg Prod.snd (e.injective (congrArg Prod.fst h))
    have hs : Summable (fun u : (ι → Γ) × I =>
        (∏ j, τ j (u.1 j)) * f (e (q,u.1)) u.2) := by
      apply Summable.of_norm
      have hbSum := hf.comp_injective hb
      change Summable (fun u : (ι → Γ) × I => ‖f (e (q,u.1)) u.2‖) at hbSum
      simpa only [norm_mul, hPhase, one_mul] using hbSum
    rw [hs.tsum_prod, finiteVolumeRelativePeriodization]
    refine tsum_congr fun γ => ?_
    change (∑' i, (∏ j, τ j (γ j)) * f (e (q,γ)) i) =
      (∏ j, τ j (γ j)) * c (e (q,γ))
    exact tsum_mul_left
  simp only [e, hImages]
  have hPair := finiteVolumeRelativePeriodization_pairing Γ χ hχ c hc
  rw [funext hτ] at hPair
  rw [hPair]
  have hs : Summable (fun u : (ι → Pt) × I => (∏ j, χ j (u.1 j)) * f u.1 u.2) := by
    apply Summable.of_norm
    simpa only [norm_mul, hWave, one_mul] using hf
  rw [hs.tsum_prod]
  exact tsum_congr fun x => mul_comm (c x) _ |>.trans tsum_mul_left.symm

/-- On the shifted native grid the root-pairing identity uses the row
phase of the field windows at every retained derivative label. -/
theorem physicalT3_uvPlanarPinnedRootImages_pairing_on_grid
    {I : Type*} (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)]
    (τ : Fin 2 → AddChar Pt ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (n : ℕ) (a : Fin (n+2) → JetLeg) (c : Fin (n+2) → AddChar (Pt ⧸ Γ) ℂ)
    (f : (Fin (n+1) → Pt) → I → ℂ)
    (hf : Summable (fun u : (Fin (n+1) → Pt) × I => ‖f u.1 u.2‖)) :
    let γ j := (a j.succ).1
    let q j := finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor (γ j), c j.succ)
    let χ j := finiteVolumeJetChargeCharacter (γ j) (q j)
    (∑ v : Fin (n+1) → Pt ⧸ Γ,
      (∑' u : (Fin (n+1) → Γ) × I,
        (∏ j, finiteVolumeBBFGridRowPhase Γ τ (γ j) (u.1 j)) *
          f (finiteVolumeRelativeImageEquiv Γ _ (v,u.1)) u.2) *
        (∏ j, χ j (infraredTorusImageEquiv Γ (v j, 0)))) =
      ∑' u : (Fin (n+1) → Pt) × I, (∏ j, χ j (u.1 j)) * f u.1 u.2 := by
  intro γ q χ
  have hNorm (j : Fin (n+1)) (x : Pt) : ‖χ j x‖ = 1 :=
    Complex.norm_exp_I_mul_ofReal _
  have h := physicalT3_uvPlanarPinnedRootImages_pairing Γ χ hNorm
    (fun j => finiteVolumeBBFGridRowPhase Γ τ (γ j))
    (fun j => finiteVolumeBBFGridCharge_restrict_eq Γ τ hτ (γ j) (c j.succ)) f hf
  convert h using 1
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [Finset.mem_univ]

/-- Reversing the order of the two exterior legs moves the pin to the
other leg. Translation by the negative displacement restores the pin,
and the opposite phase turns the resulting sum into the negative
black-first pairing. -/
theorem physicalT3_uvPlanarResidual_whiteFirst_pairing_eq_neg
    {X : Type*} [AddCommGroup X] (χ : AddChar X ℂ) (B W : X → X → ℂ)
    (hSwap : ∀ x y, W x y = -B y x)
    (hTranslate : ∀ x y t, B (x+t) (y+t) = B x y) :
    (∑' x, χ x * W 0 x) = -(∑' x, χ (-x) * B 0 x) := by
  let f (x : X) := χ x * W 0 x
  calc
    _ = ∑' x, f ((Equiv.neg X) x) := ((Equiv.neg X).tsum_eq f).symm
    _ = ∑' x, -(χ (-x) * B 0 x) := by
      apply tsum_congr
      intro x
      have hMove : B (-x) 0 = B 0 x := by
        simpa only [neg_add_cancel, zero_add] using (hTranslate (-x) 0 x).symm
      change χ (-x) * W 0 (-x) = _
      rw [hSwap, hMove, mul_neg]
    _ = _ := tsum_neg

/-- On the same flavour, a black-first quadratic satisfies the grid's
reciprocal test exactly when its two quotient mode characters agree.
The boundary twist cancels through the balanced product. -/
theorem physicalT3_uvPlanarResidual_sameFlavor_reciprocal_iff
    (Γ : AddSubgroup Pt) [Fintype (Pt ⧸ Γ)] (p : Fin 2 → ℝ × ℝ)
    (θ : AddChar Pt ℂ) (hθ : ∀ x, ‖θ x‖ = 1) (w : Fin 2)
    (χ₁ χ₂ : AddChar (Pt ⧸ Γ) ℂ) :
    let a : Fin 2 → Fin 4 := ![jetBlackLabel w, jetWhiteLabel w]
    let c : Fin 2 → AddChar (Pt ⧸ Γ) ℂ := ![χ₁,χ₂]
    let q l := finiteVolumeBBFGridMomentum Γ (finiteVolumeBBFFlavorTwist p θ)
      (infraredLabelFlavor (a l), c l)
    InfraredReciprocalMomentum (∑ l, infraredPhysicalMomenta p a q l) ↔ χ₁ = χ₂ := by
  intro a c q
  have hBlack : (jetBlackLabel w).val % 2 = 0 := by simp [jetBlackLabel]
  have hWhite : (jetWhiteLabel w).val % 2 = 1 := by simp [jetWhiteLabel]
  have hBal : InfraredBalancedLabels a := by
    have hB : (Finset.univ.filter fun l : Fin 2 => (a l).val % 2 = 0) = {0} := by
      ext l
      fin_cases l <;> simp [a, hBlack, hWhite]
    have hW : (Finset.univ.filter fun l : Fin 2 => (a l).val % 2 = 1) = {1} := by
      ext l
      fin_cases l <;> simp [a, hBlack, hWhite]
    rw [InfraredBalancedLabels, hB, hW, Finset.card_singleton, Finset.card_singleton]
  have h := (finiteVolumeBBFGrid_product_eq_one_iff Γ p θ hθ a c hBal).symm
  refine h.trans ?_
  simp only [a, c, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    hBlack, hWhite, ite_true, Nat.one_ne_zero, ite_false]
  exact mul_inv_eq_one

end TiltedIsing.Impl.RG.Packet3
