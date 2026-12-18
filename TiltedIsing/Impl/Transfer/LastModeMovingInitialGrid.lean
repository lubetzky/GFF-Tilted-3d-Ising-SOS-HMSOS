-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingGridCorrection
public import TiltedIsing.Impl.Transfer.WitnessEndpointShellGridFields
import TiltedIsing.Impl.RG.FirstTreesOutputRestriction

/-! # Spatial words in the discarded Fourier coordinates -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

private theorem lastModeGridRestriction_colourCoords {m d : ℕ} (e : Fin m ↪ Fin d)
    (v : GeneratorSpace d) :
    let B := torusFirstStepGeneratorColorEquiv d v
    torusFirstStepGeneratorColorEquiv m (lastModeGridRestriction e v) =
      (B.1 ∘ e, B.2 ∘ e) := by
  intro B
  let P := torusFirstStepGeneratorColorEquiv m
  let F : ((Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] ((Fin m → ℂ) × (Fin m → ℂ)) :=
    { toFun := fun b => (b.1 ∘ e, b.2 ∘ e)
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  suffices h : P.toLinearMap.comp (lastModeGridRestriction e) =
      F.comp (torusFirstStepGeneratorColorEquiv d).toLinearMap from
    LinearMap.congr_fun h v
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro k
  obtain ⟨i, rfl⟩ := (colorSumEquiv d).surjective k
  cases i with
  | inl i =>
    rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change P (lastModeGridRestriction e (blackVector i)) =
      F (torusFirstStepGeneratorColorEquiv d (blackVector i))
    simp only [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_black, map_sum, map_smul,
      P, witnessEndpoint_shellGridBlackCoords]
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst]
      funext j
      change (∑ k : Fin m, (if e k = i then (1 : ℂ) else 0) • Pi.single k 1) j =
        (Pi.single i (1 : ℂ) : Fin d → ℂ) (e j)
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Pi.single_apply, eq_comm]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk.symm]
      · simp
    · rw [Prod.snd_sum]
      exact Finset.sum_eq_zero fun k _ => by split <;> simp
  | inr i =>
    rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change P (lastModeGridRestriction e (whiteVector i)) =
      F (torusFirstStepGeneratorColorEquiv d (whiteVector i))
    simp only [lastModeGridRestriction, firstStepGaussianLinearGeneratorMap_white, map_sum, map_smul,
      P, witnessEndpoint_shellGridWhiteCoords]
    apply Prod.ext
    · rw [Prod.fst_sum]
      exact Finset.sum_eq_zero fun k _ => by split <;> simp
    · simp only [Prod.snd_sum, Prod.smul_snd]
      funext j
      change (∑ k : Fin m, (if e k = i then (1 : ℂ) else 0) • Pi.single k 1) j =
        (Pi.single i (1 : ℂ) : Fin d → ℂ) (e j)
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [Pi.single_apply, eq_comm]
      · intro k _ hk
        simp [Pi.single_eq_of_ne hk.symm]
      · simp

/-- The discarded positive-cutoff modes in the order used by the actual
stopping change of variables (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
@[expose] noncomputable def LastModeMovingCoordinates.discardedModeIndex
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y) :
    Fin S.discarded ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ⟨fun i => (S.order (Fin.castAdd 2 i)).val,
    fun _ _ h => Fin.ext (congrArg (fun k : Fin (S.discarded + 2) => k.val) (S.order.injective (Subtype.ext h)))⟩

/-- On the actual discarded modes, the ultraviolet spatial field agrees
with the shifted-grid site field after restricting the two flavours and
restoring the physical colour factors. The grid uses the inverse
character of the physical mode (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedSiteFields_eq_spatialOutput
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {d m : ℕ} (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2) (j : Fin (2*d)) :
    let Γ := torusFirstStepModePeriodLattice T
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let e := (S.discardedGridEmbedding ω).trans grid.symm.toEmbedding
    let B := torusFirstStepGeneratorColorEquiv S.discarded
    let v := B (lastModeGridRestriction e (∑ w : Fin 2,
      let α := if (out j).2 then jetWhiteLabel w else jetBlackLabel w
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero x))
    B (witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out (Pi.single j 1)) =
      (((n : ℂ)⁻¹ * (rB : ℂ)⁻¹) • v.2,
        ((Fintype.card (HexCoord ⧸ Γ) : ℂ) *
          (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)) • v.1) := by
  intro Γ n τ x e B v
  let W : GeneratorSpace m := ∑ w : Fin 2,
    let α := if (out j).2 then jetWhiteLabel w else jetBlackLabel w
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero x
  have hv : v = ((torusFirstStepGeneratorColorEquiv m W).1 ∘ e,
      (torusFirstStepGeneratorColorEquiv m W).2 ∘ e) :=
    lastModeGridRestriction_colourCoords e W
  rw [hv]
  have hmode (i : Fin S.discarded) :
      torusFirstStepCharacterModeIndex T (grid (e i)).2⁻¹ = S.discardedModeIndex i := by
    change torusFirstStepCharacterModeIndex T (grid (grid.symm (S.discardedGridEmbedding ω i))).2⁻¹ = _
    rw [grid.apply_symm_apply]
    simp [LastModeMovingCoordinates.discardedGridEmbedding,
      LastModeMovingCoordinates.discardedModeIndex]
    rfl
  have hleft :
      B (witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out (Pi.single j 1)) =
        let u := torusFirstStepGeneratorColorEquiv n
          (witnessSpatialOutputToEmbedding y rB rW (Function.Embedding.refl (Fin n)) out
            (Pi.single j 1))
        (u.1 ∘ S.discardedModeIndex, u.2 ∘ S.discardedModeIndex) := by
    simp only [B, witnessSpatialOutputToEmbedding, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    rfl
  rw [hleft]
  apply Prod.ext <;> funext i
  · have hi := congrArg Prod.fst
      (witnessEndpoint_shellGrid_siteFields_eq_spatialOutput y rB rW out grid p j (e i))
    dsimp only at hi
    rwa [hmode i] at hi
  · have hi := congrArg Prod.snd
      (witnessEndpoint_shellGrid_siteFields_eq_spatialOutput y rB rW out grid p j (e i))
    dsimp only at hi
    rwa [hmode i] at hi

/-- Each spatial word in the discarded ultraviolet exponent is the sum
of its zero-jet words on the two shifted flavour grids. Restriction
keeps occurrence order, including the sign of every exterior word
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedWord_eq_sum_flavours
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {d m k : ℕ} (rB rW : ℝ)
    (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2) (j : Fin k → Fin (2*d)) :
    let Γ := torusFirstStepModePeriodLattice T
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let e := (S.discardedGridEmbedding ω).trans grid.symm.toEmbedding
    let B := torusFirstStepGeneratorColorEquiv S.discarded
    let E := Fin S.discarded → ℂ
    let L := B.symm.toLinearMap.comp <|
      ((((n : ℂ)⁻¹ * (rB : ℂ)⁻¹) • LinearMap.snd ℂ E E).prod
        (((Fintype.card (HexCoord ⧸ Γ) : ℂ) *
          (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)) • LinearMap.fst ℂ E E)).comp B.toLinearMap
    let field (i : Fin k) (w : Fin 2) :=
      let x := torusFirstStepModeQuotientEquiv T (out (j i)).1
      let α := if (out (j i)).2 then jetWhiteLabel w else jetBlackLabel w
      finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero x
    ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out)
        (ExteriorAlgebra.ιMulti ℂ k (fun i => (Pi.single (j i) 1 : GeneratorSpace d))) =
      ExteriorAlgebra.map (L.comp (lastModeGridRestriction e))
        (∑ a : Fin k → Fin 2, ExteriorAlgebra.ιMulti ℂ k (fun i => field i (a i))) := by
  intro Γ n τ e B E L field
  rw [ExteriorAlgebra.map_apply_ιMulti, map_sum]
  simp only [ExteriorAlgebra.map_apply_ιMulti]
  have h (i : Fin k) :
      witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out (Pi.single (j i) 1) =
        ∑ w, (L.comp (lastModeGridRestriction e)) (field i w) := by
    rw [← map_sum]
    apply B.injective
    have hi := S.discardedSiteFields_eq_spatialOutput rB rW out grid p ω (j i)
    dsimp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prod_apply,
      LinearMap.smul_apply, LinearMap.snd_apply, LinearMap.fst_apply]
    rw [B.apply_symm_apply]
    exact hi
  change ExteriorAlgebra.ιMulti ℂ k
    (fun i => witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out (Pi.single (j i) 1)) = _
  rw [show (fun i => witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out
    (Pi.single (j i) 1)) = fun i => ∑ w, (L.comp (lastModeGridRestriction e)) (field i w) from
    funext h]
  exact (ExteriorAlgebra.ιMulti ℂ k).toMultilinearMap.map_sum
    (fun i w => (L.comp (lastModeGridRestriction e)) (field i w))

private theorem lastModeOrderedSpatialOutput_eq
    {T : RGTorusShape} {d k m : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (h : k = m + 2) (perm : Equiv.Perm (Fin (m + 2))) (t : ℂ) (ht : t ≠ 0)
    (slow : Fin k ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (discarded : Fin m ↪ Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hmode : ∀ i, slow (Fin.cast h.symm (perm.symm (Fin.castAdd 2 i))) = discarded i)
    (X : Algebra d) :
    let B := torusFirstStepGeneratorColorEquiv m
    let E := Fin m → ℂ
    let f := lastModeFourierNormalization T
    let scale := B.symm.toLinearMap.comp <|
      ((f • LinearMap.fst ℂ E E).prod (f⁻¹ • LinearMap.snd ℂ E E)).comp B.toLinearMap
    let R := ((t⁻¹ : ℂ) • LinearMap.id (M := GeneratorSpace m)).comp
      (firstTreeOutputRestriction (Fin.castAdd 2))
    ExteriorAlgebra.map (R.comp (lastModeMovingFieldChange T perm t ht).toLinearMap)
        (lastModeCarrierCast h (ExteriorAlgebra.map
          (witnessSpatialOutputToEmbedding y rB rW slow out) X)) =
      ExteriorAlgebra.map (scale.comp (witnessSpatialOutputToEmbedding y rB rW discarded out)) X := by
  cases h
  intro B E f scale R
  change ExteriorAlgebra.map (R.comp (lastModeMovingFieldChange T perm t ht).toLinearMap)
      (ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW slow out) X) = _
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 2
  apply LinearMap.ext
  intro v
  apply B.injective
  have hmode' (i : Fin m) : slow (perm.symm (Fin.castAdd 2 i)) = discarded i :=
    hmode i
  have hnorm : f ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (Nat.cast_pos.mpr Fintype.card_pos)).ne'
  let W := witnessSpatialOutputToEmbedding y rB rW slow out v
  let F := torusFirstStepGeneratorColorEquiv (m + 2)
  let G := lastModeMovingFieldChange T perm t ht
  have hG :
      F (G W) = ((f * t) • (F W).1 ∘ perm.symm, (t / f) • (F W).2 ∘ perm.symm) := by
    unfold F G lastModeMovingFieldChange lastMode_generatorChange
    simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply,
      torusFirstStepFunctionReindex, torusFirstStepScalarFunctionEquiv, LinearEquiv.coe_mk]
    rfl
  have hR (w : GeneratorSpace (m + 2)) : B (R w) =
      (t⁻¹ • (F w).1 ∘ Fin.castAdd 2, t⁻¹ • (F w).2 ∘ Fin.castAdd 2) := by
    apply Prod.ext <;> funext i
    · change t⁻¹ * w (firstTreeOutputIndex (Fin.castAdd 2) (i.castLE (by omega))) =
        t⁻¹ * w ((Fin.castAdd 2 i).castLE (by omega))
      congr 2
      simp only [firstTreeOutputIndex, Fin.val_castLE, dite_eq_left i.isLt]
      exact Fin.ext rfl
    · change t⁻¹ * w (firstTreeOutputIndex (Fin.castAdd 2) ⟨m + i.val, by omega⟩) =
        t⁻¹ * w ⟨m + 2 + (Fin.castAdd 2 i).val, by omega⟩
      congr 2
      simp only [firstTreeOutputIndex, show ¬m + i.val < m by omega, dite_false,
        Nat.add_sub_cancel_left]
  change B (R (G W)) = B (scale (witnessSpatialOutputToEmbedding y rB rW discarded out v))
  rw [hR, hG]
  dsimp only [scale, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.prod_apply,
    LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  rw [B.apply_symm_apply]
  have hspatial (i : Fin m) :
      ((F W).1 (perm.symm (Fin.castAdd 2 i)), (F W).2 (perm.symm (Fin.castAdd 2 i))) =
      let U := B (witnessSpatialOutputToEmbedding y rB rW discarded out v)
      (U.1 i, U.2 i) := by
    dsimp only [W, F, B]
    simp only [witnessSpatialOutputToEmbedding, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [hmode' i]
  apply Prod.ext <;> funext i
  · simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, show t⁻¹ * (f * t) = f by field_simp]
    exact congrArg (fun bw : ℂ × ℂ => f * bw.1) (hspatial i)
  · simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, show t⁻¹ * (t / f) = f⁻¹ by field_simp]
    exact congrArg (fun bw : ℂ × ℂ => f⁻¹ * bw.2) (hspatial i)

/-- The spatial readout used in the actual ultraviolet scalar computation,
after the stopping field change and removal of both selected modes, is
the spatial readout in discarded physical order with orthonormal Fourier
scales. The temporary rescaling of the retained fields cancels here
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.discardedSpatialOutput_eq
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {d : ℕ} (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (X : Algebra d) :
    let slow := witnessMovingRetainedEmbedding T y (sourceFastSetup S.family S.member)
    let h := (Fintype.card_congr S.order.symm).trans (Fintype.card_fin (S.discarded + 2))
    let perm := (finCongr h.symm).trans ((Fintype.equivFin _).symm.trans S.order.symm)
    let G := lastModeMovingFieldChange T perm S.scale S.scale_ne
    let R := ((S.scale⁻¹ : ℂ) • LinearMap.id (M := GeneratorSpace S.discarded)).comp
      (firstTreeOutputRestriction (Fin.castAdd 2))
    let B := torusFirstStepGeneratorColorEquiv S.discarded
    let E := Fin S.discarded → ℂ
    let f := lastModeFourierNormalization T
    let scale := B.symm.toLinearMap.comp <|
      ((f • LinearMap.fst ℂ E E).prod (f⁻¹ • LinearMap.snd ℂ E E)).comp B.toLinearMap
    ExteriorAlgebra.map (R.comp G.toLinearMap)
        (lastModeCarrierCast h (ExteriorAlgebra.map (witnessSpatialOutputToEmbedding y rB rW slow out) X)) =
      ExteriorAlgebra.map (scale.comp (witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out)) X := by
  intro slow h perm G R B E f scale
  apply lastModeOrderedSpatialOutput_eq y rB rW out h perm S.scale S.scale_ne slow
    S.discardedModeIndex _ X
  intro i
  have hperm : Fin.cast h.symm (perm.symm (Fin.castAdd 2 i)) =
      Fintype.equivFin _ (S.order (Fin.castAdd 2 i)) := by
    change (finCongr h).symm (perm.symm (Fin.castAdd 2 i)) = _
    simp [perm]
  rw [hperm]
  change ((Fintype.equivFin _).symm (Fintype.equivFin _ (S.order (Fin.castAdd 2 i)))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Substitute the two shifted Fourier grids into the original spatial
generators. The inverse-character convention exchanges the colour
tables. The factors restore the original site weights and convert
the Fourier modes to the orthonormal fields of the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
@[expose] noncomputable def lastModeSpatialGridMap
    {T : RGTorusShape} {d m : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m :=
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let f := lastModeFourierNormalization T
  let field (j : Fin (2 * d)) : GeneratorSpace m := ∑ w : Fin 2,
    let x := torusFirstStepModeQuotientEquiv T (out j).1
    let α := if (out j).2 then jetWhiteLabel w else jetBlackLabel w
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid) α JetMultiIndex.zero x
  let B := torusFirstStepGeneratorColorEquiv m
  let E := Fin m → ℂ
  let black := f * ((n : ℂ)⁻¹ * (rB : ℂ)⁻¹)
  let white := f⁻¹ * ((Fintype.card (HexCoord ⧸ Γ) : ℂ) *
    (torusFirstStepModeGauge y * (rW : ℂ)⁻¹))
  let L := B.symm.toLinearMap.comp <|
    ((black • LinearMap.snd ℂ E E).prod (white • LinearMap.fst ℂ E E)).comp B.toLinearMap
  L.comp ((Pi.basisFun ℂ (Fin (2 * d))).constr ℂ field)

/-- Restricting the ultraviolet grid substitution in both colours gives
the actual discarded spatial substitution in the original shell units
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). This identity holds on the whole generator space. -/
theorem LastModeMovingCoordinates.discardedGridRestriction_spatialGridMap
    {T : RGTorusShape} {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {d m : ℕ} (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (ω : Fin S.discarded → Fin 2) :
    let e := (S.discardedGridEmbedding ω).trans grid.symm.toEmbedding
    let B := torusFirstStepGeneratorColorEquiv S.discarded
    let E := Fin S.discarded → ℂ
    let f := lastModeFourierNormalization T
    let scale := B.symm.toLinearMap.comp <|
      ((f • LinearMap.fst ℂ E E).prod (f⁻¹ • LinearMap.snd ℂ E E)).comp B.toLinearMap
    (lastModeGridRestriction e).comp (lastModeSpatialGridMap y rB rW out grid p) =
      scale.comp (witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out) := by
  intro e B E f scale
  apply (Pi.basisFun ℂ (Fin (2 * d))).ext
  intro j
  apply B.injective
  let J := lastModeSpatialGridMap y rB rW out grid p
  let v := (Pi.basisFun ℂ (Fin (2 * d))) j
  change B (lastModeGridRestriction e (J v)) =
    B (scale (witnessSpatialOutputToEmbedding y rB rW S.discardedModeIndex out v))
  rw [lastModeGridRestriction_colourCoords e]
  have hsp := S.discardedSiteFields_eq_spatialOutput rB rW out grid p ω j
  rw [show v = Pi.single j (1 : ℂ) from Pi.basisFun_apply _ _ _]
  dsimp only [scale, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [B.apply_symm_apply, hsp]
  rw [lastModeGridRestriction_colourCoords e]
  simp only [J, lastModeSpatialGridMap, LinearMap.comp_apply, Module.Basis.constr_basis,
    ← Pi.basisFun_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let site := torusFirstStepModeQuotientEquiv T (out j).1
  let coords := torusFirstStepGeneratorColorEquiv m (∑ w : Fin 2,
    finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
      (if (out j).2 then jetWhiteLabel w else jetBlackLabel w) JetMultiIndex.zero site)
  let a := (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) : ℂ)⁻¹ * (rB : ℂ)⁻¹
  let b := (Fintype.card (HexCoord ⧸ Γ) : ℂ) * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹)
  change (fun i => (f * a) * coords.2 (e i), fun i => (f⁻¹ * b) * coords.1 (e i)) =
    (fun i => f * (a * coords.2 (e i)), fun i => f⁻¹ * (b * coords.1 (e i)))
  simp only [mul_assoc]

end TiltedIsing.Impl.Transfer
