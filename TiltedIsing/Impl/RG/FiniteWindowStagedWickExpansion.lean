-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalGaussianBridge
public import TiltedIsing.Impl.RG.FiniteWindowStagedWick
import Mathlib.Tactic

/-! # The Wick expansion of a wedge of `φ`-vectors 

For vectors `J_1, …, J_f` supported on the `φ`-block, `F(J_1 ∧ ⋯ ∧ J_f)` with
`F = partialWick g ∘ substitute` (the free step `F_j`) is the sum over subsets `s` of the legs of
`ε_s` times the Gaussian functional of the wedge of the integrated parts of the legs in `s` times
the wedge of the legs in the complement. The signs `ε_s` depend on `s` only. The proof reorders
the wedge (`exists_sign_ιMulti_piecewise`), splits `partialWick` into the external covariance
functional (`partialWick_eq_external`, repository) and uses its separation property
(`externalCovarianceFunctional_separated`, repository). -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Reference.TwoBlock

theorem ιMulti_cast {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {n n' : ℕ}
    (h : n = n') (v : Fin n' → M) :
    ExteriorAlgebra.ιMulti R n (v ∘ Fin.cast h) = ExteriorAlgebra.ιMulti R n' v := by
  subst h
  rfl

/-- Reordering a wedge so that the positions in `s` come first (PROVEN): the sign depends only on
`s`. -/
theorem exists_sign_ιMulti_piecewise {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : ℕ) (s : Finset (Fin N)) :
    ∃ ε : ℤˣ, ∀ a b : Fin N → M,
      ExteriorAlgebra.ιMulti R N (s.piecewise a b) =
        ε • (ExteriorAlgebra.ιMulti R s.card (fun k => a (s.orderEmbOfFin rfl k)) *
          ExteriorAlgebra.ιMulti R sᶜ.card (fun k => b (sᶜ.orderEmbOfFin rfl k))) := by
  classical
  have h : s.card + sᶜ.card = N := by
    have := Finset.card_add_card_compl s
    simpa using this
  let ρ : Fin (s.card + sᶜ.card) → Fin N :=
    Fin.append (fun k => s.orderEmbOfFin rfl k) (fun k => sᶜ.orderEmbOfFin rfl k)
  have hinj : Function.Injective ρ := by
    intro i j hij
    induction i using Fin.addCases with
    | left i' =>
      induction j using Fin.addCases with
      | left j' =>
        simp only [ρ, Fin.append_left] at hij
        exact congrArg (Fin.castAdd _) ((s.orderEmbOfFin rfl).injective hij)
      | right j' =>
        exfalso
        simp only [ρ, Fin.append_left, Fin.append_right] at hij
        have h1 : s.orderEmbOfFin rfl i' ∈ s := Finset.orderEmbOfFin_mem s rfl i'
        have h2 : sᶜ.orderEmbOfFin rfl j' ∈ sᶜ := Finset.orderEmbOfFin_mem sᶜ rfl j'
        rw [hij] at h1
        exact (Finset.mem_compl.1 h2) h1
    | right i' =>
      induction j using Fin.addCases with
      | left j' =>
        exfalso
        simp only [ρ, Fin.append_left, Fin.append_right] at hij
        have h1 : s.orderEmbOfFin rfl j' ∈ s := Finset.orderEmbOfFin_mem s rfl j'
        have h2 : sᶜ.orderEmbOfFin rfl i' ∈ sᶜ := Finset.orderEmbOfFin_mem sᶜ rfl i'
        rw [← hij] at h1
        exact (Finset.mem_compl.1 h2) h1
      | right j' =>
        simp only [ρ, Fin.append_right] at hij
        exact congrArg (Fin.natAdd _) ((sᶜ.orderEmbOfFin rfl).injective hij)
  have hbij : Function.Bijective ρ :=
    (Fintype.bijective_iff_injective_and_card ρ).2 ⟨hinj, by simp [h]⟩
  let σ : Fin (s.card + sᶜ.card) ≃ Fin N := Equiv.ofBijective ρ hbij
  let π : Equiv.Perm (Fin N) := (finCongr h).symm.trans σ
  refine ⟨Equiv.Perm.sign π, fun a b => ?_⟩
  have h1 : (s.piecewise a b) ∘ σ = ((s.piecewise a b) ∘ π) ∘ Fin.cast h := by
    funext k
    simp [π, σ, finCongr]
  have h2 : ExteriorAlgebra.ιMulti R (s.card + sᶜ.card) ((s.piecewise a b) ∘ σ) =
      ExteriorAlgebra.ιMulti R s.card (fun k => a (s.orderEmbOfFin rfl k)) *
        ExteriorAlgebra.ιMulti R sᶜ.card (fun k => b (sᶜ.orderEmbOfFin rfl k)) := by
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    congr 1
    funext k
    refine Fin.addCases (fun i' => ?_) (fun i' => ?_) k
    · have e : σ (Fin.castAdd _ i') = s.orderEmbOfFin rfl i' := Fin.append_left _ _ i'
      change (s.piecewise a b) (σ (Fin.castAdd _ i')) = _
      rw [e, Fin.append_left]
      exact Finset.piecewise_eq_of_mem _ _ _ (Finset.orderEmbOfFin_mem s rfl i')
    · have e : σ (Fin.natAdd _ i') = sᶜ.orderEmbOfFin rfl i' := Fin.append_right _ _ i'
      change (s.piecewise a b) (σ (Fin.natAdd _ i')) = _
      rw [e, Fin.append_right]
      exact Finset.piecewise_eq_of_notMem _ _ _ (Finset.mem_compl.1 (Finset.orderEmbOfFin_mem sᶜ rfl i'))
  rw [← h2, h1, ιMulti_cast h, AlternatingMap.map_perm, smul_smul]
  simp [Int.units_mul_self]


/-- The `φ`-block projection `φ_i ↦ φ_i`, `ξ_i ↦ 0` factors through the split `shiftGen`
(PROVEN): `phiEmbedGen (phiGen (shiftGen J)) = J` for `J` supported on the `φ`-block. -/
theorem phiEmbedGen_phiGen_shiftGen {m : ℕ} (J : Gen m) (hJ : ∀ i, ¬ InPhiBlock i → J i = 0) :
    phiEmbedGen (phiGen (shiftGen J)) = J := by
  have hsingle : ∀ i : Fin (4 * m), phiEmbedGen (phiGen (shiftGen (Pi.single i (1 : ℂ) : Gen m))) =
      if InPhiBlock i then (Pi.single i (1 : ℂ) : Gen m) else 0 := by
    intro i
    by_cases hi : i.val < 2 * m
    · have hx : (⟨i.val + 2 * m, by omega⟩ : Fin (4 * m)) ≠ i := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dif_pos hi]
      simp only [map_add, phiGen_single]
      rw [phiPart_of_le (i := ⟨i.val + 2 * m, by omega⟩) (by simp), map_zero, add_zero,
        phiEmbedGen_phiPart hi, if_pos (by simpa [InPhiBlock] using hi), single_eq_basisFun]
    · rw [single_eq_basisFun, shiftGen, Module.Basis.constr_basis, dif_neg hi, map_zero, map_zero]
      simp [InPhiBlock, hi]
  have hJsum : J = ∑ i, J i • (Pi.single i (1 : ℂ) : Gen m) := by
    funext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hJsum]
  simp only [map_sum, map_smul, hsingle]
  funext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · by_cases hk : InPhiBlock k
    · simp [hk]
    · simp [hk, hJ k hk]
  · intro i _ hik
    by_cases hi : InPhiBlock i <;> simp [hi, Pi.single_apply, hik.symm]
  · simp


theorem ιMulti_of_card_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (h : n = 0) (v : Fin n → M) : ExteriorAlgebra.ιMulti R n v = 1 := by
  subst h
  exact ExteriorAlgebra.ιMulti_zero_apply v

/-- The reordering sign of the empty subset is `1` (PROVEN). -/
theorem ιMulti_piecewise_empty {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (N : ℕ) (a b : Fin N → M) :
    ExteriorAlgebra.ιMulti R N ((∅ : Finset (Fin N)).piecewise a b) =
      (1 : ℤˣ) • (ExteriorAlgebra.ιMulti R (∅ : Finset (Fin N)).card
        (fun k => a ((∅ : Finset (Fin N)).orderEmbOfFin rfl k)) *
        ExteriorAlgebra.ιMulti R (∅ᶜ : Finset (Fin N)).card
          (fun k => b ((∅ᶜ : Finset (Fin N)).orderEmbOfFin rfl k))) := by
  classical
  have h0 : (∅ : Finset (Fin N)).card = 0 := rfl
  have hc : (∅ᶜ : Finset (Fin N)).card = N := by simp
  rw [one_smul, ιMulti_of_card_eq_zero h0 _, one_mul, Finset.piecewise_empty]
  have he : (fun k => b ((∅ᶜ : Finset (Fin N)).orderEmbOfFin rfl k)) = b ∘ Fin.cast hc := by
    funext k
    have := Finset.orderEmbOfFin_unique' (s := (∅ᶜ : Finset (Fin N))) (rfl : (∅ᶜ : Finset (Fin N)).card = _)
      (f := (Fin.castOrderIso hc).toOrderEmbedding) (fun x => by simp)
    have h2 := congrArg (fun g => g k) this
    rw [Function.comp_apply, ← h2]
    rfl
  rw [he, ιMulti_cast hc]

/-- **The Wick expansion of a wedge of `φ`-vectors** (PROVEN): there are signs `ε_s ∈ {±1}`,
depending on the subset `s` of legs only, such that for every tuple `J` of `φ`-block vectors
`partialWick g (substitute (J_1 ∧ ⋯ ∧ J_f))` is the sum over `s` of `ε_s` times the diagonal Gaussian
functional of the wedge of the integrated parts of the legs in `s` times the wedge of the legs in
the complement. -/
theorem partialWick_substitute_ιMulti {m : ℕ} (g : Fin m → ℂ) (f : ℕ) :
    ∃ ε : Finset (Fin f) → ℤˣ, ε ∅ = 1 ∧ ∀ J : Fin f → Gen m, (∀ l i, ¬ InPhiBlock i → J l i = 0) →
      partialWick g (substitute (ExteriorAlgebra.ιMulti ℂ f J)) =
        ∑ s : Finset (Fin f), ε s •
          (gaussianCovarianceFunctional (Matrix.diagonal g)
            (ExteriorAlgebra.ιMulti ℂ s.card
              (fun k => xiGen (shiftGen (J (s.orderEmbOfFin rfl k))))) •
            ExteriorAlgebra.ιMulti ℂ sᶜ.card (fun k => J (sᶜ.orderEmbOfFin rfl k))) := by
  classical
  have key : ∀ s : Finset (Fin f), ∃ ε : ℤˣ, (s = ∅ → ε = 1) ∧
      ∀ a b : Fin f → GeneratorSpace m × GeneratorSpace m,
        ExteriorAlgebra.ιMulti ℂ f (s.piecewise a b) =
          ε • (ExteriorAlgebra.ιMulti ℂ s.card (fun k => a (s.orderEmbOfFin rfl k)) *
            ExteriorAlgebra.ιMulti ℂ sᶜ.card (fun k => b (sᶜ.orderEmbOfFin rfl k))) := by
    intro s
    by_cases hs : s = ∅
    · subst hs
      exact ⟨1, fun _ => rfl, ιMulti_piecewise_empty f⟩
    · obtain ⟨ε, hε⟩ := exists_sign_ιMulti_piecewise (R := ℂ)
        (M := GeneratorSpace m × GeneratorSpace m) f s
      exact ⟨ε, fun h => absurd h hs, hε⟩
  choose ε hε0 hε using key
  refine ⟨ε, hε0 ∅ rfl, fun J hJ => ?_⟩
  rw [partialWick_eq_external]
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Function.comp_apply]
  have h1 : splitAlg (substitute (ExteriorAlgebra.ιMulti ℂ f J)) =
      ExteriorAlgebra.ιMulti ℂ f (fun l => (xiGen (shiftGen (J l)), phiGen (shiftGen (J l)))) := by
    simp only [substitute, splitAlg, ExteriorAlgebra.map_apply_ιMulti]
    rfl
  rw [h1]
  let Y : Fin f → GeneratorSpace m × GeneratorSpace m := fun l => (xiGen (shiftGen (J l)), 0)
  let X : Fin f → GeneratorSpace m × GeneratorSpace m := fun l => (0, phiGen (shiftGen (J l)))
  have h2 : (fun l => (xiGen (shiftGen (J l)), phiGen (shiftGen (J l)))) = Y + X := by
    funext l; simp [Y, X]
  have hadd := (ExteriorAlgebra.ιMulti ℂ f).toMultilinearMap.map_add_univ Y X
  simp only [AlternatingMap.coe_multilinearMap] at hadd
  rw [h2, hadd, map_sum, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hε s Y X]
  have hY : ExteriorAlgebra.ιMulti ℂ s.card (fun k => Y (s.orderEmbOfFin rfl k)) =
      ExteriorAlgebra.map (LinearMap.inl ℂ (GeneratorSpace m) (GeneratorSpace m))
        (ExteriorAlgebra.ιMulti ℂ s.card
          (fun k => xiGen (shiftGen (J (s.orderEmbOfFin rfl k))))) := by
    rw [ExteriorAlgebra.map_apply_ιMulti]; rfl
  have hX : ExteriorAlgebra.ιMulti ℂ sᶜ.card (fun k => X (sᶜ.orderEmbOfFin rfl k)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ (GeneratorSpace m) (GeneratorSpace m))
        (ExteriorAlgebra.ιMulti ℂ sᶜ.card
          (fun k => phiGen (shiftGen (J (sᶜ.orderEmbOfFin rfl k))))) := by
    rw [ExteriorAlgebra.map_apply_ιMulti]; rfl
  rw [hY, hX, Units.smul_def, map_zsmul, map_zsmul, externalCovarianceFunctional_separated,
    Units.smul_def, AlgHom.map_smul_of_tower, phiEmbed, ExteriorAlgebra.map_apply_ιMulti]
  congr 3
  funext k
  exact phiEmbedGen_phiGen_shiftGen _ (hJ _)

end TiltedIsing.Impl.RG
