-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2
public import TiltedIsing.Impl.RG.TorusFirstStepImageCollisionReserve
public import TiltedIsing.Impl.RG.TorusFatTransformationLocality
import Mathlib.Tactic

/-! # MI-2 on the collision rows and the row summation

The regular difference MI-2 of `torusFirstStep_commonBBFImageIdentification_of_MI2`
is a sum over ordered rows `q` of the weighted differences
`e^{c √(N s)} ‖A_reg(q) − B_reg(q)‖`. This file disposes of every row whose
legs are not pairwise distinct occurrences, and sums the remaining rows by
their supports:
* on a row with a repeated generator the torus regular part vanishes (the
  exterior product of the row vanishes);
* two equal non-root legs of the same colour cancel in the bulk regular part
  (exchange of their two lifts; the size cut depends only on the inputs);
* a non-root leg at the root position with the root colour (a pinned-root
  collision) contributes to the bulk regular part only through lifts at a
  nonzero period, whose planar support pays `e^{-c √(N s)}` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), against the planar rooted budget of the window bound;
* on the collision-free rows the differences are summed over rows by the
  ordering count `torusFirstStep_rowGenerator_tsum_le` (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] is the
  per-row estimate left open, `hreg`).
-/

public section
open scoped BigOperators Classical ENNReal

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann

private theorem anchoredTreeLength_nonneg_of_mem''
    {S : Finset FieldOccurrence} {root : FieldOccurrence} (hr : root ∈ S) :
    0 ≤ anchoredTreeLength S := by
  obtain ⟨T, _, hT, _⟩ := anchoredTreeLength_attains_minimum S ⟨root, hr⟩
  rw [hT, supportTreeCost]
  apply Finset.sum_nonneg
  intro e _
  induction e using Sym2.inductionOn with
  | hf x y => exact Real.sqrt_nonneg _

/-! ### Collisions of an ordered row -/

/-- Two distinct non-root legs of a row at the same quotient position with
the same colour. -/
@[expose] def TorusFirstStepRepeatedTail {Γ : AddSubgroup HexCoord} {n : ℕ}
    (q : TorusFirstStepImageRow Γ n) : Prop :=
  ∃ i j : Fin (n + 1), i ≠ j ∧ q.2 i = q.2 j ∧ q.1 i.succ = q.1 j.succ

/-- A row whose generators are not pairwise distinct has a repeated tail or a
pinned-root collision. -/
theorem torusFirstStepImageRow_collision_of_not_injective (T : RGTorusShape) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hq : ¬ Function.Injective (torusFirstStepImageRowGenerator T n q)) :
    TorusFirstStepRepeatedTail q ∨ ∃ j, TorusFirstStepRootCollision q j := by
  have hgen : torusFirstStepImageRowGenerator T n q = (torusFirstStepImageSiteEquiv T).symm ∘
      (fun i => (Fin.cons (α := fun _ => HexCoord ⧸ rgPeriodLattice T.basis) 0 q.2 i, q.1 i)) := by
    funext i
    exact torusFirstStepImageRowGenerator_eq_symm T n q i
  rw [hgen, Equiv.comp_injective] at hq
  simp only [Function.Injective, not_forall] at hq
  obtain ⟨u, v, huv, hne⟩ := hq
  revert huv hne
  refine Fin.cases (fun v => ?_) (fun i v => ?_) u v
  · refine Fin.cases (fun _ h => (h rfl).elim) (fun j h _ => ?_) v
    simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.injEq] at h
    exact Or.inr ⟨j, h.1.symm, h.2.symm⟩
  · refine Fin.cases (fun h _ => ?_) (fun j h hne => ?_) v
    · simp only [Fin.cons_zero, Fin.cons_succ, Prod.mk.injEq] at h
      exact Or.inr ⟨i, h.1, h.2⟩
    · simp only [Fin.cons_succ, Prod.mk.injEq] at h
      exact Or.inl ⟨i, j, fun hij => hne (congrArg Fin.succ hij), h.1, h.2⟩

/-- The torus regular part vanishes on a row with a repeated generator. -/
theorem torusFirstStepImageTorusRegular_eq_zero_of_not_injective
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (a : ℝ)
    (n : ℕ) (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hq : ¬ Function.Injective (torusFirstStepImageRowGenerator T n q)) :
    torusFirstStepImageTorusRegular F β ξ hT D y a n q = 0 := by
  have h := torusFirstStepImageTorusRowPhase_norm_le T y n q
  rw [if_neg hq] at h
  have h0 : torusFirstStepImageTorusRowPhase T y n q = 0 := norm_le_zero_iff.mp h
  unfold torusFirstStepImageTorusRegular
  rw [h0, zero_mul]

/-- The actual ordered bulk tuple is the ordered support coefficient of the
signed global coefficient of its canonical tuple. -/
theorem torusFirstStepBulkOrderedTuple_eq_orderedSupport
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    {n : ℕ} (v : Fin n → FieldOccurrence) (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
    torusFirstStepBulkOrderedTuple Q D L M sites v i =
      initialEndpoint_orderedSupport (fun S => initialEndpoint_signedGlobalCoefficient
        (firstSourceFiniteInputMap ∅)
        (firstSourceCombinedCoefficient Q D.cutoff.weights (fun _ => 1) 0 ∅ 0 ∘
          firstSourceFiniteInputMap ∅)
        L M D.cutoff D.profile.toFun D.cutoff.d.val 1 sites
        (firstBulkZeroSourceTupleEquiv i) S) v := by
  unfold torusFirstStepBulkOrderedTuple initialEndpoint_orderedSupport
  congr
  exact Subsingleton.elim _ _

/-- **Repeated tails cancel in the bulk regular part.** Two distinct
non-root legs of the same colour at the same quotient position: exchanging
their lifts reverses the ordering sign and keeps the boundary characters, and
the size cut depends only on the canonical inputs. -/
theorem torusFirstStepImageBulkRegular_eq_zero_of_repeatedTail
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a : ℝ) (n : ℕ)
    (q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n)
    (hq : TorusFirstStepRepeatedTail q) :
    torusFirstStepImageBulkRegular Q D L M sites T y a n q = 0 := by
  obtain ⟨i, j, hij, hx, hb⟩ := hq
  let Γ := rgPeriodLattice T.basis
  let σ := Equiv.swap i j
  let σ' := Equiv.swap i.succ j.succ
  have hσ' : i.succ ≠ j.succ := fun h => hij (Fin.succ_injective _ h)
  have hswap {Y : Type} (g : Fin (n + 1) → Y) (h : g i = g j) (k : Fin (n + 1)) :
      g (σ k) = g k := by
    by_cases hi : k = i
    · subst k
      simpa [σ] using h.symm
    · by_cases hj : k = j
      · subst k
        simpa [σ] using h
      · simp [σ, Equiv.swap_apply_of_ne_of_ne hi hj]
  let e : ((Fin (n + 1) → Γ) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) ≃
      ((Fin (n + 1) → Γ) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    { toFun := fun p => (p.1 ∘ σ, p.2)
      invFun := fun p => (p.1 ∘ σ, p.2)
      left_inv := by intro p; ext k <;> simp [σ]
      right_inv := by intro p; ext k <;> simp [σ] }
  let f (p : (Fin (n + 1) → Γ) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℂ :=
    if torusFirstStepImageBulkLarge T a p then 0 else
      torusFirstStepImageBulkValue Q D L M sites T y n q p
  have hval (p : (Fin (n + 1) → Γ) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
      torusFirstStepImageBulkValue Q D L M sites T y n q (e p) =
        -torusFirstStepImageBulkValue Q D L M sites T y n q p := by
    have htw : (∏ k, torusFirstStepImageTwist T y n q.1 k ((e p).1 k)) =
        ∏ k, torusFirstStepImageTwist T y n q.1 k (p.1 k) := by
      have hτ : torusFirstStepImageTwist T y n q.1 i = torusFirstStepImageTwist T y n q.1 j := by
        unfold torusFirstStepImageTwist
        rw [hb]
      calc
        (∏ k, torusFirstStepImageTwist T y n q.1 k ((e p).1 k)) =
            ∏ k, torusFirstStepImageTwist T y n q.1 (σ k) (p.1 (σ k)) := by
          apply Finset.prod_congr rfl
          intro k _
          rw [hswap (torusFirstStepImageTwist T y n q.1) hτ k]
          rfl
        _ = _ := Equiv.prod_comp σ (fun k => torusFirstStepImageTwist T y n q.1 k (p.1 k))
    let q' := torusFirstStepImageColourFlip q
    let v (γ : Fin (n + 1) → Γ) (k : Fin (n + 2)) := firstTreePlanarOccurrence
      (Fin.cons (α := fun _ => HexCoord) 0
        (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q'.2, γ)) k, q'.1 k)
    have hv : v (e p).1 = v p.1 ∘ σ' := by
      funext k
      refine Fin.cases ?_ (fun m => ?_) k
      · have h0 : σ' 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i).symm
          (Fin.succ_ne_zero j).symm
        simp only [Function.comp_apply, h0, v, Fin.cons_zero]
      · have hm : σ' m.succ = (σ m).succ := by
          by_cases hi : m = i
          · subst m; simp [σ, σ']
          · by_cases hj : m = j
            · subst m; simp [σ, σ']
            · have h1 : m.succ ≠ i.succ := fun h => hi (Fin.succ_injective _ h)
              have h2 : m.succ ≠ j.succ := fun h => hj (Fin.succ_injective _ h)
              simp [σ, σ', Equiv.swap_apply_of_ne_of_ne hi hj, Equiv.swap_apply_of_ne_of_ne h1 h2]
        have hcol : q'.1 (σ m).succ = q'.1 m.succ := by
          have hb' : (fun k : Fin (n + 1) => q'.1 k.succ) i = (fun k : Fin (n + 1) => q'.1 k.succ) j := by
            simp only [q', torusFirstStepImageColourFlip, hb]
          exact hswap (fun k : Fin (n + 1) => q'.1 k.succ) hb' m
        have hpos : (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q'.2, (e p).1)) m =
            (finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q'.2, p.1)) (σ m) := by
          have hq2 : q'.2 (σ m) = q'.2 m := hswap q'.2 hx m
          change infraredTorusImageEquiv Γ (q'.2 m, p.1 (σ m)) =
            infraredTorusImageEquiv Γ (q'.2 (σ m), p.1 (σ m))
          rw [hq2]
        simp only [v, Function.comp_apply, hm, Fin.cons_succ, hpos, hcol]
    unfold torusFirstStepImageBulkValue
    dsimp only
    rw [htw]
    change _ * torusFirstStepBulkOrderedTuple Q D L M sites (v (e p).1) p.2 =
      -(_ * torusFirstStepBulkOrderedTuple Q D L M sites (v p.1) p.2)
    rw [hv, torusFirstStepBulkOrderedTuple_eq_orderedSupport,
      torusFirstStepBulkOrderedTuple_eq_orderedSupport,
      initialEndpoint_orderedSupport_swap _ _ _ _ hσ', mul_neg]
  have hf (p : (Fin (n + 1) → Γ) × FirstTreeInputTupleIndex FirstTreeCanonicalInput) :
      f (e p) = -f p := by
    have hl : torusFirstStepImageBulkLarge T a (e p) ↔ torusFirstStepImageBulkLarge T a p :=
      Iff.rfl
    unfold f
    by_cases h : torusFirstStepImageBulkLarge T a p
    · rw [if_pos (hl.2 h), if_pos h, neg_zero]
    · rw [if_neg (fun h' => h (hl.1 h')), if_neg h, hval]
  have hsum : (∑' p, f p) = -∑' p, f p := by
    calc
      (∑' p, f p) = ∑' p, f (e p) := (e.tsum_eq f).symm
      _ = ∑' p, -f p := tsum_congr hf
      _ = -∑' p, f p := tsum_neg
  have h2 : (2 : ℂ) * ∑' p, f p = 0 := by
    rw [two_mul]
    nth_rewrite 2 [hsum]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### Pinned-root collisions -/

/-- **Pinned-root collisions in the bulk regular part.** On a row with a
non-root leg at the root position and the root colour, a lift putting that
leg at the origin repeats the root occurrence, and every other lift puts it
at a nonzero period, so its planar support pays the winding rate
(`torusFirstStep_rootCollision_degreeMass_le_of_rootedSupport`, the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). Summed over rows and degrees with the weight `(n + 2)!⁻¹`,
the weighted bulk regular parts of these rows are bounded by the planar
rooted budget with the stretched spatial weight `e^{c √s · len}`. -/
theorem torusFirstStepImageBulkRegular_rootCollision_mass_le
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (D : TorusFirstStepCutoff)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ HexCoord)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (a c N s : ℝ) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hsystole : ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 → N ≤ momentumNorm (p.1, p.2)) :
    (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ *
      ∑' q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
        if ∃ j, TorusFirstStepRootCollision q j then
          ENNReal.ofReal (Real.exp (c * Real.sqrt (N * s)) *
            ‖torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) else 0) ≤
      ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
        ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          ENNReal.ofReal (Real.exp (c * Real.sqrt s * anchoredTreeLength S) *
            ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
              D.profile.toFun D.cutoff.d.val 1 sites i S‖) else 0 := by
  let Γ := rgPeriodLattice T.basis
  have hres := torusFirstStep_rootCollision_degreeMass_le_of_rootedSupport Q D L M sites Γ
    0 c N s hc hs hsystole (fun _ _ _ => 1) (fun _ _ _ _ => by simp) (fun _ => 1)
    (fun _ => zero_le_one)
  dsimp only at hres
  set rate := Real.exp (c * Real.sqrt (N * s)) with hrate
  let pos (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
    finiteVolumeRelativeImageEquiv Γ (Fin (n + 1)) (q.2, γ)
  let row (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ) :=
    fun j => firstTreePlanarOccurrence (Fin.cons (α := fun _ => HexCoord) 0 (pos n q γ) j, q.1 j)
  let X (n : ℕ) (q : TorusFirstStepImageRow Γ n) (γ : Fin (n + 1) → Γ)
      (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) : ℝ≥0∞ :=
    if ∃ j, TorusFirstStepRootCollision q j ∧ pos n q γ j ≠ 0 then
      ENNReal.ofReal (1 * Real.exp (0 * firstSourceTupleSize i) *
        ‖(∏ j, (1 : AddChar Γ ℂ) (γ j)) * torusFirstStepBulkOrderedTuple Q D L M sites
          (row n q γ) i‖) else 0
  -- pointwise bound on one pinned-root collision row
  have hrow (n : ℕ) (q : TorusFirstStepImageRow Γ n) (hq : ∃ j, TorusFirstStepRootCollision q j) :
      ENNReal.ofReal (rate * ‖torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) ≤
        ENNReal.ofReal rate * ∑' γ, ∑' i, X n (torusFirstStepImageColourFlip q) γ i := by
    obtain ⟨j, hj⟩ := hq
    have hjf : TorusFirstStepRootCollision (torusFirstStepImageColourFlip q) j := by
      refine ⟨hj.1, ?_⟩
      simp only [torusFirstStepImageColourFlip, hj.2]
    rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
    gcongr
    rw [ofReal_norm]
    unfold torusFirstStepImageBulkRegular
    refine le_trans enorm_tsum_le_tsum_enorm ?_
    rw [ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun γ => ENNReal.tsum_le_tsum fun i => ?_
    have hval : ‖torusFirstStepImageBulkValue Q D L M sites T y n q (γ, i)‖ =
        ‖torusFirstStepBulkOrderedTuple Q D L M sites
          (row n (torusFirstStepImageColourFlip q) γ) i‖ := by
      have hphase : ‖∏ k, torusFirstStepImageTwist T y n q.1 k (γ k)‖ = 1 := by
        rw [norm_prod]
        exact Finset.prod_eq_one fun k _ => torusFirstStepImageBoundaryCharacter_norm T y _ _
      unfold torusFirstStepImageBulkValue
      dsimp only
      rw [norm_mul, hphase, one_mul]
    have hle : ‖(if torusFirstStepImageBulkLarge T a (γ, i) then 0 else
        torusFirstStepImageBulkValue Q D L M sites T y n q (γ, i))‖ₑ ≤
        ‖torusFirstStepImageBulkValue Q D L M sites T y n q (γ, i)‖ₑ := by
      split_ifs
      · simp
      · exact le_rfl
    refine le_trans hle ?_
    rw [← ofReal_norm, hval]
    by_cases hp : pos n (torusFirstStepImageColourFlip q) γ j = 0
    · have hni : ¬ Function.Injective (row n (torusFirstStepImageColourFlip q) γ) := by
        intro hinj
        have h0 : row n (torusFirstStepImageColourFlip q) γ 0 =
            row n (torusFirstStepImageColourFlip q) γ j.succ := by
          simp only [row, Fin.cons_zero, Fin.cons_succ, hp]
          congr 2
          exact hjf.2.symm
        exact Fin.succ_ne_zero j (hinj h0).symm
      rw [torusFirstStepBulkOrderedTuple_eq_orderedSupport,
        initialEndpoint_orderedSupport_repeated _ _ hni, norm_zero, ENNReal.ofReal_zero]
      exact bot_le
    · have hX : X n (torusFirstStepImageColourFlip q) γ i = ENNReal.ofReal
          ‖torusFirstStepBulkOrderedTuple Q D L M sites
            (row n (torusFirstStepImageColourFlip q) γ) i‖ := by
        unfold X
        rw [if_pos ⟨j, hjf, hp⟩]
        simp only [AddChar.one_apply, Finset.prod_const_one, one_mul, zero_mul, Real.exp_zero]
      rw [hX]
  let flip (n : ℕ) : TorusFirstStepImageRow Γ n ≃ TorusFirstStepImageRow Γ n :=
    { toFun := torusFirstStepImageColourFlip
      invFun := torusFirstStepImageColourFlip
      left_inv := fun q => by simp [torusFirstStepImageColourFlip]
      right_inv := fun q => by simp [torusFirstStepImageColourFlip] }
  have hone : ENNReal.ofReal rate * ENNReal.ofReal (Real.exp (-c * Real.sqrt (N * s))) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    simp
  calc
    _ ≤ ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q : TorusFirstStepImageRow Γ n,
          ENNReal.ofReal rate * ∑' γ, ∑' i, X n (torusFirstStepImageColourFlip q) γ i := by
        refine ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left
          (ENNReal.tsum_le_tsum fun q => ?_) bot_le
        split_ifs with hq
        · exact hrow n q hq
        · exact bot_le
    _ = ENNReal.ofReal rate * ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ *
          ∑' q : TorusFirstStepImageRow Γ n, ∑' γ, ∑' i, X n q γ i := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun n => ?_
        rw [ENNReal.tsum_mul_left, ← mul_assoc, mul_comm _ (ENNReal.ofReal rate), mul_assoc]
        congr 2
        exact (flip n).tsum_eq (fun q => ∑' γ, ∑' i, X n q γ i)
    _ ≤ ENNReal.ofReal rate * (ENNReal.ofReal (Real.exp (-c * Real.sqrt (N * s))) *
          ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
            ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput, ENNReal.ofReal
              ((1 * Real.exp (c * Real.sqrt s * anchoredTreeLength S)) *
                Real.exp (0 * firstSourceTupleSize i) *
                ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
                  D.profile.toFun D.cutoff.d.val 1 sites i S‖) else 0) := by
        gcongr
    _ = _ := by
        rw [← mul_assoc, hone, one_mul]
        simp only [one_mul, zero_mul, Real.exp_zero, mul_one]

/-- The planar rooted budget with a stretched spatial weight `e^{w · len}`,
`w ≤ a`, is at most four times the finite-window marked bound of the planar
first step at spatial exponent `a` (`torusFirstStep_bulkGlobal_sizeMoment_of_windows`). -/
theorem torusFirstStepImageBulk_spatialBudget_le_of_windows
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (D : TorusFirstStepCutoff)
    (sites : ℕ ≃ HexCoord) (a η w : ℝ) (hη : 0 ≤ η) (hw : 0 ≤ w) (hwa : w ≤ a) (δ : ℝ≥0∞)
    (hplanar : ∀ m (root : Fin (2*m)), (∑' i, ENNReal.ofReal
      (Real.exp (12*η*(firstSourceTupleSize i : ℝ))) * firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1) D.profile.toFun
          D.cutoff.d.val 1 (firstTreeWindowSite sites m) i)
        (firstTreeWindowOutput sites m) a root) ≤ δ) :
    (∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
        ∑' i : FirstTreeInputTupleIndex FirstTreeCanonicalInput,
          ENNReal.ofReal (Real.exp (w * anchoredTreeLength S) *
            ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
              D.profile.toFun D.cutoff.d.val 1 sites i S‖) else 0) ≤ 4 * δ := by
  let reserve (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) :=
    ENNReal.ofReal (Real.exp (12*η*(firstSourceTupleSize i : ℝ)))
  let f (i : FirstTreeInputTupleIndex FirstTreeCanonicalInput) (S : Finset FieldOccurrence) :=
    ENNReal.ofReal (‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val 1 sites i S‖ * Real.exp (a * anchoredTreeLength S))
  have hwin (x : FieldOccurrence) : (∑' i, reserve i * ∑' S : Finset FieldOccurrence,
      if x ∈ S then f i S else 0) ≤ δ :=
    torusFirstStep_bulkGlobal_sizeMoment_of_windows Q L M D.cutoff (fun _ => 1) D.profile.toFun
      D.cutoff.d.val a η 1 sites δ x hplanar
  calc _ ≤ ∑' S : Finset FieldOccurrence, ∑' α : Fin 4, if (α, 0) ∈ S then
        (∑' i, reserve i * f i S) else 0 := by
        refine ENNReal.tsum_le_tsum fun S => ENNReal.tsum_le_tsum fun α => ?_
        by_cases hS : (α, (0 : ℤ × ℤ)) ∈ S
        · rw [if_pos hS, if_pos hS]
          refine ENNReal.tsum_le_tsum fun i => ?_
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
          apply ENNReal.ofReal_le_ofReal
          have hlen := anchoredTreeLength_nonneg_of_mem'' hS
          have h1 : Real.exp (w * anchoredTreeLength S) ≤ Real.exp (a * anchoredTreeLength S) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hwa hlen)
          have h2 : 1 ≤ Real.exp (12 * η * (firstSourceTupleSize i : ℝ)) :=
            Real.one_le_exp (by positivity)
          set g := ‖firstTreeSourceGlobalCoefficient Q L M D.cutoff (fun _ => 1)
            D.profile.toFun D.cutoff.d.val 1 sites i S‖
          have hg : 0 ≤ g := norm_nonneg _
          calc Real.exp (w * anchoredTreeLength S) * g ≤ Real.exp (a * anchoredTreeLength S) * g :=
                mul_le_mul_of_nonneg_right h1 hg
            _ ≤ Real.exp (12 * η * (firstSourceTupleSize i : ℝ)) *
                (Real.exp (a * anchoredTreeLength S) * g) :=
                le_mul_of_one_le_left (by positivity) h2
            _ = _ := by ring
        · rw [if_neg hS, if_neg hS]
    _ = ∑' α : Fin 4, ∑' i, reserve i * ∑' S : Finset FieldOccurrence,
        if (α, (0 : ℤ × ℤ)) ∈ S then f i S else 0 := by
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun α => ?_
        calc _ = ∑' S : Finset FieldOccurrence, ∑' i,
              if (α, (0 : ℤ × ℤ)) ∈ S then reserve i * f i S else 0 := by
              refine tsum_congr fun S => ?_
              by_cases hS : (α, (0 : ℤ × ℤ)) ∈ S
              · rw [if_pos hS]
                exact tsum_congr fun i => by rw [if_pos hS]
              · rw [if_neg hS]
                exact (ENNReal.tsum_eq_zero.mpr fun i => by rw [if_neg hS]).symm
          _ = _ := ENNReal.tsum_comm
          _ = _ := by
              refine tsum_congr fun i => ?_
              rw [← ENNReal.tsum_mul_left]
              refine tsum_congr fun S => ?_
              by_cases hS : (α, (0 : ℤ × ℤ)) ∈ S
              · rw [if_pos hS, if_pos hS]
              · rw [if_neg hS, if_neg hS, mul_zero]
    _ ≤ ∑' _ : Fin 4, δ := ENNReal.tsum_le_tsum fun α => hwin (α, 0)
    _ = 4 * δ := by
        rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-! ### The row summation (f′) -/

private theorem ofReal_natInv_mul (k : ℕ) (hk : k ≠ 0) {x : ℝ} :
    ENNReal.ofReal ((k : ℝ)⁻¹ * x) = (k : ℝ≥0∞)⁻¹ * ENNReal.ofReal x := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hk'.le), ENNReal.ofReal_inv_of_pos hk',
    ENNReal.ofReal_natCast]

/-- **MI-2 from the collision-free rows.** Let the weighted regular difference
of every row whose legs are pairwise distinct occurrences be bounded by a
function `G` of its support, with the rooted sum of `G` over supports of size
`n + 2` containing a root occurrence at the origin, summed over `n`, bounded by
`Xg`. Then the regular difference of MI-2, summed over all ordered rows with
the weight `(n + 2)!⁻¹`, is summable in the degree with total at most
`Xg + 4 δP`: repeated tails cancel, pinned-root collisions are paid by the
planar window bound (requires `c √s ≤ aP`), and the collision-free rows are
counted by `torusFirstStep_rowGenerator_tsum_le`. -/
theorem torusFirstStep_MI2_of_collisionFree
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (a aP ηP c N s : ℝ) (hηP : 0 ≤ ηP) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (hcs : c * Real.sqrt s ≤ aP)
    (hsystole : ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 → N ≤ momentumNorm (p.1, p.2))
    (δP : ℝ≥0∞) (hδP : δP ≠ ⊤)
    (hplanar : ∀ m (root : Fin (2*m)), (∑' i, ENNReal.ofReal
      (Real.exp (12*ηP*(firstSourceTupleSize i : ℝ))) * firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1) D.profile.toFun
          D.cutoff.d.val 1 (firstTreeWindowSite sites m) i)
        (firstTreeWindowOutput sites m) aP root) ≤ δP)
    (G : Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞) (Xg : ℝ≥0∞) (hXg : Xg ≠ ⊤)
    (hG : (∑' n : ℕ, ∑ b : Bool, ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      if U.card = n + 2 then
        (if (torusFirstStepImageSiteEquiv T).symm (0, b) ∈ U then G U else 0) else 0) ≤ Xg)
    (hreg : ∀ n q, Function.Injective (torusFirstStepImageRowGenerator T n q) →
      ENNReal.ofReal (Real.exp (c * Real.sqrt (N * s)) *
        ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
          torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) ≤
        G (Finset.univ.image (torusFirstStepImageRowGenerator T n q))) :
    let Breg (n : ℕ) := ∑ q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ((n + 2).factorial : ℝ)⁻¹ * (Real.exp (c * Real.sqrt (N * s)) *
        ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
          torusFirstStepImageBulkRegular Q D L M sites T y a n q‖)
    Summable Breg ∧ (∑' n, Breg n) ≤ (Xg + 4 * δP).toReal := by
  intro Breg
  set rate := Real.exp (c * Real.sqrt (N * s)) with hrate
  let Γ := rgPeriodLattice T.basis
  let dif (n : ℕ) (q : TorusFirstStepImageRow Γ n) :=
    rate * ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
      torusFirstStepImageBulkRegular Q D L M sites T y a n q‖
  let A (n : ℕ) (q : TorusFirstStepImageRow Γ n) : ℝ≥0∞ :=
    if Function.Injective (torusFirstStepImageRowGenerator T n q) then
      G (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) else 0
  let B (n : ℕ) (q : TorusFirstStepImageRow Γ n) : ℝ≥0∞ :=
    if ∃ j, TorusFirstStepRootCollision q j then
      ENNReal.ofReal (rate * ‖torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) else 0
  have hpt (n : ℕ) (q : TorusFirstStepImageRow Γ n) : ENNReal.ofReal (dif n q) ≤ A n q + B n q := by
    by_cases hinj : Function.Injective (torusFirstStepImageRowGenerator T n q)
    · have hA : A n q = G (Finset.univ.image (torusFirstStepImageRowGenerator T n q)) := if_pos hinj
      rw [hA]
      exact le_trans (hreg n q hinj) le_self_add
    · have hA : A n q = 0 := if_neg hinj
      have h0 := torusFirstStepImageTorusRegular_eq_zero_of_not_injective F β ξ hT D y a n q hinj
      rw [hA, zero_add]
      rcases torusFirstStepImageRow_collision_of_not_injective T n q hinj with hrt | hrc
      · have hB0 := torusFirstStepImageBulkRegular_eq_zero_of_repeatedTail Q D L M sites T y a n q hrt
        have : dif n q = 0 := by simp only [dif, h0, hB0, sub_zero, norm_zero, mul_zero]
        rw [this, ENNReal.ofReal_zero]
        exact bot_le
      · have hB : B n q = ENNReal.ofReal
            (rate * ‖torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) := if_pos hrc
        rw [hB]
        simp only [dif, h0, zero_sub, norm_neg, le_refl]
  have hfac (n : ℕ) : ((n + 2).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero _)
  have hfac' (n : ℕ) : ((n + 2).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hAsum : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, A n q) ≤ Xg := by
    refine le_trans (ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left
      (torusFirstStep_rowGenerator_tsum_le T n G) bot_le) ?_
    refine le_trans (le_of_eq (tsum_congr fun n => ?_)) hG
    rw [← mul_assoc, ENNReal.inv_mul_cancel (hfac n) (hfac' n), one_mul]
  have hBsum : (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, B n q) ≤ 4 * δP :=
    (torusFirstStepImageBulkRegular_rootCollision_mass_le Q D L M sites T y a c N s hc hs
      hsystole).trans (torusFirstStepImageBulk_spatialBudget_le_of_windows Q L M D sites aP ηP
        (c * Real.sqrt s) hηP (mul_nonneg hc (Real.sqrt_nonneg s)) hcs δP hplanar)
  have hX : Xg + 4 * δP ≠ ⊤ := by finiteness
  have hmain := torusFirstStep_degreeSummable_of_ofReal_le
    (fun n (q : TorusFirstStepImageRow Γ n) => ((n + 2).factorial : ℝ)⁻¹ * dif n q)
    (fun n q => by positivity) hX ?_
  · exact hmain
  calc (∑' n, ∑' q : TorusFirstStepImageRow Γ n,
        ENNReal.ofReal (((n + 2).factorial : ℝ)⁻¹ * dif n q))
      = ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, ENNReal.ofReal (dif n q) := by
        refine tsum_congr fun n => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun q => ofReal_natInv_mul _ (Nat.factorial_ne_zero _)
    _ ≤ ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, (A n q + B n q) :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul_of_nonneg_left
          (ENNReal.tsum_le_tsum fun q => hpt n q) bot_le
    _ = (∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, A n q) +
          ∑' n, ((n + 2).factorial : ℝ≥0∞)⁻¹ * ∑' q, B n q := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun n => ?_
        rw [ENNReal.tsum_add, mul_add]
    _ ≤ Xg + 4 * δP := add_le_add hAsum hBsum

/-! ### The comparison contract from the collision-free rows -/

/-- The comparison contract is monotone in its total budget. -/
theorem torusFirstStepCommonBBFImageIdentification_mono
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    {Q : RGCoefficientSplitCertificate F β hβ ξ hξ} {hT : T ∈ F.tori}
    {D : TorusFirstStepCutoff} {L : ℕ+} {M : Dimers.PlaneHoneycombMatching}
    {sites : ℕ ≃ HexCoord} {y : Fin 3 → ℂ}
    {terms : ℕ → Algebra (torusFirstStepSiteCount T)}
    {I E X : ℕ → Type*}
    {net : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → E n → ℤ × ℤ}
    {regular : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → ℂ}
    {exceptionalTorus exceptionalBulk :
      (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → X n → ℂ}
    {ell : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → I n → ℝ}
    {size : (n : ℕ) → X n → ℝ}
    {weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ}
    {c a N s : ℝ} {Bregular Bexceptional : ℕ → ℝ} {B B' : ℝ}
    (h : TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms I E X net regular
      exceptionalTorus exceptionalBulk ell size weight c a N s Bregular Bexceptional B)
    (hB : B ≤ B') :
    TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms I E X net regular
      exceptionalTorus exceptionalBulk ell size weight c a N s Bregular Bexceptional B' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.trans hB⟩

/-- **The comparison contract from the collision-free rows.** The contract of
`torusFirstStep_commonBBFImageIdentification_of_MI2` with MI-2 discharged by
`torusFirstStep_MI2_of_collisionFree`: the only hypothesis left of MI-2 is the
per-row bound `hreg` on the rows whose legs are pairwise distinct occurrences
(the marked-Gram step of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] after the whole-tuple reindexing),
summed through a support function `G` with finite rooted sum `Xg`. The total
budget is uniform in the torus and the twist as soon as `Xg`, `Bt`, `δP` are. -/
theorem torusFirstStep_commonBBFImageIdentification_of_collisionFree
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence]
    {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} {T : RGTorusShape}
    (Q : RGCoefficientSplitCertificate F β hβ ξ hξ) (hT : T ∈ F.tori)
    (D : TorusFirstStepCutoff) (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (sites : ℕ ≃ HexCoord) (y : Fin 3 → ℂ)
    (a sT ηT aP ηP c N s C : ℝ) (ha : 0 < a) (hsT : 0 ≤ sT) (hηT : 0 < ηT) (haP : 0 ≤ aP)
    (hηP : 0 < ηP) (hc : 0 ≤ c) (hN : 0 ≤ N) (hs : 0 ≤ s) (hC : 0 ≤ C)
    (hNn : N ≤ C * (T.scale : ℝ)) (hcs : c * Real.sqrt s ≤ aP)
    (hsystole : ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 → N ≤ momentumNorm (p.1, p.2))
    (Bt δP : ℝ≥0∞) (hBt : Bt ≠ ⊤) (hδP : δP ≠ ⊤)
    (htorus : ∀ b : Bool, torusFirstTreesFullFootprintRootedMass D y 1 sT ηT 0
      (torusFirstStepImageSiteEquiv T)
      (torusFirstStepImageTorusBase F β ξ hT D.cutoff.weights y (E := Finset.univ)) (0, b) ≤ Bt)
    (hplanar : ∀ m (root : Fin (2*m)), (∑' i, ENNReal.ofReal
      (Real.exp (12*ηP*(firstSourceTupleSize i : ℝ))) * firstTreeMarkedPolynomialNorm
        (firstTreeCanonicalSourceSeriesTerm Q L M D.cutoff (fun _ => 1) D.profile.toFun
          D.cutoff.d.val 1 (firstTreeWindowSite sites m) i)
        (firstTreeWindowOutput sites m) aP root) ≤ δP)
    (hslow : ∃ scalar V, TorusFirstStepSlowOutputClauses F β ξ hT D.cutoff y 0
      (torusFirstStepImageTorusTerms F β ξ hT D y) scalar V)
    (G : Finset (Fin (2 * torusFirstStepSiteCount T)) → ℝ≥0∞) (Xg : ℝ≥0∞) (hXg : Xg ≠ ⊤)
    (hG : (∑' n : ℕ, ∑ b : Bool, ∑' U : Finset (Fin (2 * torusFirstStepSiteCount T)),
      if U.card = n + 2 then
        (if (torusFirstStepImageSiteEquiv T).symm (0, b) ∈ U then G U else 0) else 0) ≤ Xg)
    (hreg : ∀ n q, Function.Injective (torusFirstStepImageRowGenerator T n q) →
      ENNReal.ofReal (Real.exp (c * Real.sqrt (N * s)) *
        ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
          torusFirstStepImageBulkRegular Q D L M sites T y a n q‖) ≤
        G (Finset.univ.image (torusFirstStepImageRowGenerator T n q))) :
    let K := initialEndpoint_bulkSignedKernel Q L M D.cutoff (fun _ => 1)
      D.profile.toFun D.cutoff.d.val sites
    let p₀ := (rgPeriodLattice_exists_ne_zero T.basis).choose
    let terms := torusFirstStepImageTorusTerms F β ξ hT D y
    let weight : (n : ℕ) → TorusFirstStepImageRow (rgPeriodLattice T.basis) n → ℝ :=
      fun n _ => ((n + 2).factorial : ℝ)⁻¹
    let rate := Real.exp (c * Real.sqrt (N * s))
    let Bbulk (n : ℕ) := ∑ q, weight n q * ‖torusFirstStepImagePhysicalBulkRow T y K n q‖
    let Breg (n : ℕ) := ∑ q : TorusFirstStepImageRow (rgPeriodLattice T.basis) n,
      ((n + 2).factorial : ℝ)⁻¹ * (rate *
        ‖torusFirstStepImageTorusRegular F β ξ hT D y a n q -
          torusFirstStepImageBulkRegular Q D L M sites T y a n q‖)
    let Bexc (n : ℕ) := ∑ q, weight n q * (rate *
      (‖torusFirstStepImageTorusExceptional F β ξ hT D y a n q‖ +
        ‖torusFirstStepImageBulkExceptional Q D L M sites T y a n q‖))
    let B := (4 * δP).toReal + (Xg + 4 * δP).toReal +
      Real.exp (c ^ 2 * (C * s) / (4 * (2 * ηT * a))) * (2 * Bt).toReal +
      Real.exp (c ^ 2 * (C * s) / (4 * (12 * ηP * a))) * (4 * δP).toReal
    TorusFirstStepCommonBBFImageIdentification Q hT D L M sites y terms
      (fun _ => Bool) (fun _ => Unit) (fun _ => Empty)
      (fun _ _ i _ => if i then p₀ else 0)
      (fun n q i => if i then torusFirstStepImageGaugedTorusRow T y terms n q -
        torusFirstStepImagePhysicalBulkRow T y K n q
        else torusFirstStepImagePhysicalBulkRow T y K n q)
      (fun _ _ x => x.elim) (fun _ _ x => x.elim)
      (fun _ _ i => if i then Real.sqrt (N * s) else 0)
      (fun _ x => x.elim) weight c a N s (fun n => Bbulk n + Breg n + Bexc n) (fun _ => 0) B := by
  intro K p₀ terms weight rate Bbulk Breg Bexc B
  obtain ⟨hBreg, hBsum⟩ := torusFirstStep_MI2_of_collisionFree Q hT D L M sites y a aP ηP c N s
    hηP.le hc hs hcs hsystole δP hδP hplanar G Xg hXg hG hreg
  have h := torusFirstStep_commonBBFImageIdentification_of_MI2 Q hT D L M sites y
    a sT ηT aP ηP c N s C ha hsT hηT haP hηP hc hN hs hC hNn Bt δP hBt hδP htorus hplanar hslow
    Breg hBreg (fun n => le_rfl)
  refine torusFirstStepCommonBBFImageIdentification_mono h ?_
  dsimp only [B]
  gcongr

/-! ### The systole parameter -/

/-- **Systole of a torus of an admissible family.** Every nonzero period has
Euclidean length at least `n / (6 C)`, with `C` the shape constant
(`rgPeriodDistance_lower_of_shape`, Definition 4.3 [`def:rg-admissible`]; the flat diagonal
distance is at most the coordinate `ℓ¹` length, which is at most twice the
Euclidean length). This is the hypothesis `hsystole` with `N = n / (6 C)`. -/
theorem torusFirstStep_systole_momentumNorm {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) {T : RGTorusShape} (hT : T ∈ F.tori) :
    ∀ p ∈ rgPeriodLattice T.basis, p ≠ 0 →
      (T.scale : ℝ) / (6 * F.shapeConstant) ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) := by
  intro p hp hp0
  have hH := F.shapeConstant_pos
  have hlow := rgPeriodDistance_lower_of_shape T F.shapeConstant hH (F.bounded_shape T hT) p hp hp0
  have hup := (periodDistance_comparison true (realHex p) 0).2
  rw [sub_zero] at hup
  have h1 : |(p.1 : ℝ)| ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) :=
    Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : |(p.2 : ℝ)| ≤ momentumNorm ((p.1 : ℝ), (p.2 : ℝ)) :=
    Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hc : coordinateLength (realHex p) = |(p.1 : ℝ)| + |(p.2 : ℝ)| := rfl
  have h6 : (T.scale : ℝ) / (6 * F.shapeConstant) = (T.scale : ℝ) / (3 * F.shapeConstant) / 2 := by
    field_simp
    ring
  rw [h6]
  linarith

end TiltedIsing.Impl.RG

/-! ## Statements (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] at the first integration)

`torusFirstStep_MI2_of_collisionFree` — a conditional helper (`..._of_...`),
not a source statement. Source steps covered: the repeated-occurrence rows
(on the torus the exterior word of a repeated generator is zero; in the bulk
two equal non-root legs cancel by exchanging their lifts), the pinned-root
collisions (a nonzero period from the root, paid by the planar support length,
the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]), and the row/degree summation of the
regular differences. Source step NOT covered and left as the hypothesis
`hreg`: the explicit difference estimate of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] on rows with
pairwise distinct legs (lifting the contraction tree, the periodized
propagator bound, the marked Gram identity per contraction determinant).
The extra condition `c √s ≤ aP` only fixes the (free) winding constant `c`
below the planar spatial exponent; the source's `c` is unspecified.

`torusFirstStep_commonBBFImageIdentification_of_collisionFree` — the contract
`TorusFirstStepCommonBBFImageIdentification` (owned ) with the budget
`B = 4δP + (Xg + 4δP) + e^{c²Cs/(8ηT a)} 2Bt + e^{c²Cs/(48ηP a)} 4δP`.

`torusFirstStep_systole_momentumNorm` — Definition 4.3 [`def:rg-admissible`] (bounded shape):
every nonzero period of a torus of an admissible family has Euclidean length
at least `n / (6C)`.
-/
