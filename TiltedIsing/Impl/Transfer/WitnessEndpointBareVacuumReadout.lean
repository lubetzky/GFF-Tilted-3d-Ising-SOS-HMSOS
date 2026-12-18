-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumDegree
import Mathlib.Tactic

/-! # Pinning the fixed-degree block to the signed physical word sum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- The complete site assignments in a fixed-degree mixed block split
into the absolute marked word and the ordinary words at the remaining
ordered vertices. This is the summand appearing in
`witnessEndpoint_bareMixedBBF_eq_degreeSum_of_distinct`
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeBlock_eq_splitWords
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (root err : Fin (r + 1)) (b : ℕ) (f : Fin r → ℕ)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s : ℝ) (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    let Γ := torusFirstStepModePeriodLattice T
    let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
    let idx := site ∘ finiteVolumeBBFSiteLeg Γ
    let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
    let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
    let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
    let mark (z : Fin (b + 2) → JetLeg × Q[Γ]) :=
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn z then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    let K (words : Fin (r + 1) → List (JetLeg × Q[Γ])) :=
      let lab := firstTreeInputSlotLabel words
      finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
        (idx ∘ lab) (idx ∘ lab) (v ∘ lab)
    witnessEndpointBareMixedDegreeBlock y rB rW out Y (root.insertNth b f)
      root err τ g κ ρ s X U v =
      ∑ z : Fin (b + 2) → JetLeg × Q[Γ],
        ∑ x : (j : Fin r) → Fin (f j + 2) → JetLeg × Q[Γ],
          (mark z * ∏ j, ((f j + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u (root.succAbove j)) (f j)
              (black ∘ x j) (fun i => (x j i).1) (fun i => (x j i).2)) •
            K (root.insertNth (List.ofFn z) (fun j => List.ofFn (x j))) := by
  intro Γ site idx C black u mark K
  let F : Fin (r + 1) → ℕ := root.insertNth b f
  let W := JetLeg × Q[Γ]
  have hroot : F root + 2 = b + 2 := by simp [F]
  have hord (j : Fin r) : F (root.succAbove j) + 2 = f j + 2 := by simp [F]
  let er : (Fin (b + 2) → W) ≃ (Fin (F root + 2) → W) :=
    Equiv.arrowCongr (finCongr hroot.symm) (Equiv.refl W)
  let eo (j : Fin r) : (Fin (f j + 2) → W) ≃ (Fin (F (root.succAbove j) + 2) → W) :=
    Equiv.arrowCongr (finCongr (hord j).symm) (Equiv.refl W)
  let e : ((Fin (b + 2) → W) × ((j : Fin r) → Fin (f j + 2) → W)) ≃
      ((i : Fin (r + 1)) → Fin (F i + 2) → W) :=
    (er.prodCongr (Equiv.piCongrRight eo)).trans
      (root.insertNthEquiv (fun i => Fin (F i + 2) → W))
  have he₀ (z x) : e (z, x) root = er z := by
    change Fin.insertNth (α := fun i => Fin (F i + 2) → W) root (er z) (fun j => eo j (x j)) root = _
    simp
  have he₁ (z x) (j : Fin r) : e (z, x) (root.succAbove j) = eo j (x j) := by
    change Fin.insertNth (α := fun i => Fin (F i + 2) → W) root (er z)
      (fun j => eo j (x j)) (root.succAbove j) = _
    simp
  have hlist {a b : ℕ} (h : a = b) (z : Fin b → W) :
      List.ofFn (Equiv.arrowCongr (finCongr h.symm) (Equiv.refl W) z) = List.ofFn z := by
    subst b
    rfl
  have hwords (z x) :
      (fun i => List.ofFn (e (z, x) i)) =
        root.insertNth (List.ofFn z) (fun j => List.ofFn (x j)) := by
    funext i
    induction i using root.succAboveCases
    · rw [he₀, Fin.insertNth_apply_same]
      exact hlist hroot z
    · rename_i j
      rw [he₁, Fin.insertNth_apply_succAbove]
      exact hlist (hord j) (x j)
  let R (z : (i : Fin (r + 1)) → Fin (F i + 2) → W) (i : Fin (r + 1)) : ℂ :=
    if i = root then
      ∑ j : WitnessBareSiteWords k, if witnessBareSiteWord out j = List.ofFn (z i) then
        witnessBareSiteCoefficient y rB rW out Y j else 0
    else ((F i + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
      (u i) (F i) (black ∘ z i) (fun j => (z i j).1) (fun j => (z i j).2)
  have hR₀ (z x) : R (e (z, x)) root = mark z := by
    have hw : List.ofFn (er z) = List.ofFn z := hlist hroot z
    simp only [R, ite_true, he₀, hw, mark]
  have hphys {m n : ℕ} (h : m = n) (V : FiniteVolumeJetChart Γ) (q : Fin (n + 2) → W) :
      let q' := Equiv.arrowCongr (finCongr (congrArg (· + 2) h).symm) (Equiv.refl W) q
      ((m + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
        V m (black ∘ q') (fun i => (q' i).1) (fun i => (q' i).2) =
      ((n + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
        V n (black ∘ q) (fun i => (q i).1) (fun i => (q i).2) := by
    subst n
    rfl
  have hR₁ (z x) (j : Fin r) :
      R (e (z, x)) (root.succAbove j) =
        ((f j + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
          (u (root.succAbove j)) (f j) (black ∘ x j) (fun i => (x j i).1)
          (fun i => (x j i).2) := by
    simp only [R, Fin.succAbove_ne, ite_false, he₁]
    have hd : F (root.succAbove j) = f j := by simp [F]
    exact hphys hd _ (x j)
  change (∑ z, (∏ i, R z i) • K (fun i => List.ofFn (z i))) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro x _
  rw [hwords, Fin.prod_univ_succAbove _ root, hR₀]
  simp only [hR₁]

set_option backward.isDefEq.respectTransparency false in
/-- The actual signed balanced input has no odd complete-degree block.
At the marked vertex this follows from the spatial word itself. At
ordinary vertices it follows from balance of the physical charts,
including the chart discrepancy (Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeBlock_eq_zero_of_odd
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ¬ ∀ i, Even (f i + 2)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hX : WitnessGridChartBalanced X) (hU : WitnessGridChartBalanced U)
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U v = 0 := by
  let Γ := torusFirstStepModePeriodLattice T
  let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
  have hu (i : Fin (r + 1)) : WitnessGridChartBalanced (u i) := by
    dsimp only [u]
    split_ifs
    · intro n a ha x
      rw [lp.coeFn_sub, Pi.sub_apply, hX n a ha x, hU n a ha x, sub_zero]
    · exact hX
    · exact hU
  push Not at hf
  obtain ⟨i, hi⟩ := hf
  unfold witnessEndpointBareMixedDegreeBlock
  apply Finset.sum_eq_zero
  intro z _
  let R (j : Fin (r + 1)) : ℂ :=
    if j = root then
      ∑ w : WitnessBareSiteWords k, if witnessBareSiteWord out w = List.ofFn (z j) then
        witnessBareSiteCoefficient y rB rW out Y w else 0
    else ((f j + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s
      (u j) (f j) (fun a => decide ((z j a).1.1.val % 2 = 0))
      (fun a => (z j a).1) (fun a => (z j a).2)
  have hzero : R i = 0 := by
    by_cases h : i = root
    · rw [show R i = _ from ite_eq_left h]
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      intro hj
      apply hi
      rw [← List.length_ofFn (f := z i), ← hj]
      unfold witnessBareSiteWord
      split_ifs with he
      · rw [List.length_ofFn]
        exact he
      · simp
    · rw [show R i = _ from ite_eq_right h]
      have hbal : ¬ InfraredBalancedLabels (fun j => (z i j).1.1) := by
        intro hb
        obtain ⟨a, ha⟩ := infraredBalancedLabels_even _ hb
        exact hi ⟨a, by omega⟩
      have hz := (witnessGridChartBalanced_iff_decode Γ κ ρ s hρ hs (u i)).mp
        (hu i) _ _ hbal (fun j => (z i j.succ).2 - (z i 0).2)
      simp [finiteVolumeBBFPhysicalInput, hz]
  change (∏ j, R j) • _ = 0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hzero, zero_smul]

/-- The signed physical word sum with one marked vertex and one
ordinary chart discrepancy at prescribed distinct ordered slots. -/
@[expose] noncomputable def witnessEndpointBareMixedGrouped
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (field : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) : Algebra d :=
  let Γ := torusFirstStepModePeriodLattice T
  let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
  let idx := site ∘ finiteVolumeBBFSiteLeg Γ
  let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ WitnessBareSiteWords k
  let word : I → List (JetLeg × Q[Γ]) :=
    Sum.elim finiteVolumeBBFSiteWord (witnessBareSiteWord out)
  let u (j : Fin r) := if root.succAbove j = err then X - U
    else if (root.succAbove j).val < err.val then X else U
  let input (j : Fin r) : I → ℂ :=
    Sum.elim (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s (u j))
      (fun n => (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ))) (fun _ => 0)
  let mark := witnessBareSiteCoefficient y rB rW out Y
  let rootCoefficient (z : List (JetLeg × Q[Γ])) :=
    ∑ v, if witnessBareSiteWord out v = z then mark v else 0
  let K := fun words : Fin (r + 1) → List (JetLeg × Q[Γ]) =>
    let lab := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
      (idx ∘ lab) (idx ∘ lab) (field ∘ lab)
  (∑ v : Fin r → I, ∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
    (rootCoefficient z * ∏ j, input j (v j)) • K (root.insertNth z (word ∘ v)))

set_option backward.isDefEq.respectTransparency false in
/-- The fixed chart discrepancy in the actual signed grouped shell term
is exactly the sum of its even complete-degree blocks. This checks the
degree restriction used in the scalar majorant against the original
physical summand (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedGrouped_eq_filteredDegreeBlocks
    {T : RGTorusShape} {k d r : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (root err : Fin (r + 1)) (hne : err ≠ root)
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hX : WitnessGridChartBalanced X) (hU : WitnessGridChartBalanced U)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (field : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d) :
    witnessEndpointBareMixedGrouped y rB rW out Y root err τ κ ρ s X U g field =
      ∑ l : Fin (2 * k), ∑ f : Fin r → Fin (2 * d),
        let degrees : Fin (r + 1) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
        @ite (Algebra d) (0 < l.val ∧ (∀ i, Even (degrees i + 2))) (Classical.propDecidable _)
          (witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root err τ g κ ρ s X U field) 0 := by
  let Γ := torusFirstStepModePeriodLattice T
  let site := Fintype.equivFin (FiniteVolumeBBFGridLeg Γ)
  let idx := site ∘ finiteVolumeBBFSiteLeg Γ
  let C := Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site.symm i) (site.symm j)
  let black (l : JetLeg × Q[Γ]) := decide (l.1.1.val % 2 = 0)
  let I := FiniteVolumeBBFSiteWordIndex Γ d ⊕ WitnessBareSiteWords k
  let word : I → List (JetLeg × Q[Γ]) :=
    Sum.elim finiteVolumeBBFSiteWord (witnessBareSiteWord out)
  let u (j : Fin r) := if root.succAbove j = err then X - U
    else if (root.succAbove j).val < err.val then X else U
  let input (j : Fin r) : I → ℂ :=
    Sum.elim (finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s (u j))
      (fun n => (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ))) (fun _ => 0)
  let mark := witnessBareSiteCoefficient y rB rW out Y
  let rootCoefficient (z : List (JetLeg × Q[Γ])) :=
    ∑ v, if witnessBareSiteWord out v = z then mark v else 0
  let K := fun words : Fin (r + 1) → List (JetLeg × Q[Γ]) =>
    let lab := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily words) (black ∘ lab)
      (idx ∘ lab) (idx ∘ lab) (field ∘ lab)
  change (∑ v : Fin r → I, ∑ z ∈ Finset.univ.image (witnessBareSiteWord out),
    (rootCoefficient z * ∏ j, input j (v j)) • K (root.insertNth z (word ∘ v))) = _
  rw [witnessEndpoint_bareMixedBBF_eq_degreeSum_of_distinct y rB rW out Y root err hne
    τ κ ρ s hρ hs X U hX hU C black idx field]
  apply Finset.sum_congr rfl
  intro l _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  let degrees : Fin (r + 1) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
  let B := witnessEndpointBareMixedDegreeBlock y rB rW out Y degrees root err
    τ g κ ρ s X U field
  let F (z : List (JetLeg × Q[Γ])) := ∑ x : (j : Fin r) →
      Fin ((f j).val + 2) → JetLeg × Q[Γ],
    (rootCoefficient z * ∏ j, (((f j).val + 2).factorial : ℂ)⁻¹ *
      finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u j) (f j).val
        (black ∘ x j) (fun i => (x j i).1) (fun i => (x j i).2)) •
      K (root.insertNth z (fun j => List.ofFn (x j)))
  change (∑ z : Fin (l.val + 1) → JetLeg × Q[Γ], F (List.ofFn z)) =
    @ite (Algebra d) (0 < l.val ∧ (∀ i, Even (degrees i + 2))) (Classical.propDecidable _) B 0
  by_cases hl : 0 < l.val
  · have hlen : l.val - 1 + 2 = l.val + 1 := by omega
    let e : (Fin (l.val + 1) → JetLeg × Q[Γ]) ≃ (Fin (l.val - 1 + 2) → JetLeg × Q[Γ]) :=
      Equiv.arrowCongr (finCongr hlen.symm) (Equiv.refl _)
    have hlist (z : Fin (l.val + 1) → JetLeg × Q[Γ]) : List.ofFn (e z) = List.ofFn z := by
      apply List.ofFn_inj'.mpr
      exact Fin.sigma_eq_of_eq_comp_cast hlen rfl
    have hspl := witnessEndpoint_bareMixedDegreeBlock_eq_splitWords y rB rW out Y
      root err (l.val - 1) (fun j => (f j).val) τ g κ ρ s X U field
    change B = ∑ z : Fin (l.val - 1 + 2) → JetLeg × Q[Γ], F (List.ofFn z) at hspl
    rw [← e.sum_comp (fun z => F (List.ofFn z))] at hspl
    simp only [hlist] at hspl
    rw [← hspl]
    by_cases he : ∀ i, Even (degrees i + 2)
    · rw [ite_eq_left ⟨hl, he⟩]
    · rw [ite_eq_right (fun h => he h.2)]
      exact witnessEndpoint_bareMixedDegreeBlock_eq_zero_of_odd y rB rW out Y
        degrees he root err τ g κ ρ s hρ hs X U hX hU field
  · rw [ite_eq_right (fun h => hl h.1)]
    apply Finset.sum_eq_zero
    intro z _
    have hm : rootCoefficient (List.ofFn z) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      apply ite_eq_right
      intro hj
      have hlen := congrArg List.length hj
      rw [List.length_ofFn] at hlen
      have hl₀ : l.val = 0 := by omega
      unfold witnessBareSiteWord at hlen
      split_ifs at hlen with h
      · rw [List.length_ofFn, hl₀, zero_add] at hlen
        rw [hlen] at h
        exact (by decide : ¬ Even 1) h
    simp only [F, hm, zero_mul, zero_smul, Finset.sum_const_zero]

end TiltedIsing.Impl.Transfer
