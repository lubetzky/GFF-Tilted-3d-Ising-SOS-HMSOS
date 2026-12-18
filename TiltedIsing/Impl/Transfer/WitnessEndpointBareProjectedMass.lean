-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalReadout
public import TiltedIsing.Impl.Transfer.WitnessEndpointBarePhysicalOrder
public import TiltedIsing.Impl.Transfer.WitnessEndpointBareVacuumReadout
import Mathlib.Tactic

/-! # Weighted readout of the nonconstant mixed bare shell -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Half-scale weight of an outgoing word in the anchored insertion norm.
The branching factorial is accounted for when applying the readout. -/
@[expose] noncomputable def witnessEndpointBareOutputWeight
    {Γ : AddSubgroup (ℤ × ℤ)} (anchor : Q[Γ]) (κ ρ s : ℝ) (ζ : ℂ)
    {m : ℕ} (α : Fin m → JetLeg) (x : Fin m → Q[Γ]) : ℝ :=
  ((ρ ^ m * (s / 2) ^ ((m : ℝ) / 2 - 2) * ‖ζ⁻¹ ^ (m / 2)‖) *
    (s / 2) ^ jetWordOrder α) *
    finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cons anchor x)

set_option backward.isDefEq.respectTransparency false in
/-- A linear readout bounded on outgoing exterior words is controlled by
the weighted mass of the actual signed nonconstant degree block. The
retained fields in the readout may already be actively projected
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedDegreeBlock_readout_le_of_wordBound
    {T : RGTorusShape} {k d r : ℕ} (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * k) → QuotientHexVertex (rgPeriodLattice T.basis)) (Y : Algebra k)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i + 2)) (root err : Fin (r + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (g : Fin 2 → ℝ × ℝ → ℂ)
    (κ ρ s cGram : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hGram : 0 < cGram)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (v : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    (anchor : Q[torusFirstStepModePeriodLattice T]) (ζ : ℂ)
    (read : Algebra d →ₗ[ℂ] ℂ) (B : ℝ)
    (hread : ∀ (m : ℕ) (α : Fin m → JetLeg)
        (x : Fin m → Q[torusFirstStepModePeriodLattice T]),
      ‖read (ExteriorAlgebra.ιMulti ℂ m (fun j => v (α j, x j)))‖ ≤
        B * witnessEndpointBareOutputWeight anchor κ ρ s ζ α x) :
    let P := witnessEndpointBareMixedDegreeBlock y rB rW out Y f root err τ g κ ρ s X U v
    ‖((r + 1).factorial : ℂ)⁻¹ * read (P - grassmannScalarPart d P • 1)‖ ≤
      B * witnessEndpointBareMixedSelectionMass y rB rW out Y f root err
        anchor τ g κ ρ s cGram ζ X U := by
  intro P
  rw [show P - grassmannScalarPart d P • 1 = _ from
    witnessEndpoint_bareMixedDegreeBlock_sub_scalar_eq_unitContractions
      y rB rW out Y f hf root err τ g κ ρ s cGram hρ hs hGram X U v]
  unfold witnessEndpointBareMixedSelectionMass
  simp only [map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun S _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  unfold witnessEndpointBareMixedSelectedMass
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  simp only [map_smul, smul_eq_mul]
  rw [norm_mul, norm_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hread _ α z)
    (norm_nonneg (_ : ℂ))) (norm_nonneg (((r + 1).factorial : ℂ)⁻¹))).trans_eq ?_
  let a := jetKernelOneStepDatumOfFiber (Nat.succ_pos r) f e.val S b
  let Γ := torusFirstStepModePeriodLattice T
  let u (i : Fin (r + 1)) := if i = err then X - U else if i.val < err.val then X else U
  let K (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
    if a.mask i α then
      ∑ j : WitnessBareSiteWords k, ((ρ ^ (f i + 2) * (Real.sqrt s) ^ (f i + 2) : ℝ) : ℂ) *
        (if witnessBareSiteWord out j = List.ofFn
          (fun j => (α (Fin.cast (a.length i).symm j), x (Fin.cast (a.length i).symm j))) then
          witnessBareSiteCoefficient y rB rW out Y j else 0)
    else 0
  let K' (i : Fin (r + 1)) (α : Fin (a.family.words i).length → JetLeg)
      (x : Fin (a.family.words i).length → Q[Γ]) :=
    if i = root then K i α x else
      ((f i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
  let K'' (i : Fin (r + 1)) : (Fin (a.family.words i).length → JetLeg) →
      (Fin (a.family.words i).length → Q[Γ]) → ℂ :=
    if h : i = root then h.symm ▸ K root else
      fun α x => ((f i + 2).factorial : ℂ)⁻¹ * a.quotientInput Γ τ κ s u i α x
  have hK : K'' = K' := by
    funext i
    by_cases hi : i = root
    · subst i
      simp [K'', K']
    · simp [K'', K', hi]
  let J := witnessEndpointBareUnitPairing Γ τ g s cGram
  let M (i : Fin (r + 1)) : ℂ := ((ρ ^ (f i + 2) * (Real.sqrt s) ^ (f i + 2) : ℝ) : ℂ)
  let F : ℂ := (∏ i, M i) * (((cGram * s : ℝ) : ℂ)⁻¹) ^ a.pairs
  let G := ‖((r + 1).factorial : ℂ)⁻¹‖
  let w := ρ ^ a.external * (s / 2) ^ ((a.external : ℝ) / 2 - 2) *
    ‖ζ⁻¹ ^ (a.external / 2)‖
  let h := (s / 2) ^ jetWordOrder α
  let pos := finiteVolumeJetBBFPositionWeight Γ κ (s / 2) (Fin.cons anchor z)
  conv_lhs =>
    change G * (‖(F * (∏ j, (s : ℂ) ^ (α j).2.order))⁻¹ *
      jetKernelOneStepContraction a.family J K' α z‖ * (B * (w * h * pos)))
  conv_rhs =>
    change B * (w * G * h * pos *
      ‖(F * (s : ℂ) ^ jetWordOrder α)⁻¹ * jetKernelOneStepContraction a.family J K'' α z‖)
  have hprod : (∏ j, (s : ℂ) ^ (α j).2.order) = (s : ℂ) ^ jetWordOrder α := by
    simp only [jetWordOrder, Finset.prod_pow_eq_pow_sum]
  rw [hK, hprod]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The actual grouped bare-shell nonconstant sector has summable readout
whenever its outgoing word readout is bounded in the half-scale weight
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_bareMixedGroupedReadout_le_of_wordBound
    {T : RGTorusShape} {n d : ℕ} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff)
    (out : Fin (2 * n) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin d ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (Y : Algebra n) (hY : SpatialKernelColourBalanced out Y)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (v : HexCoord)
    (hv : (v : HexCoord ⧸ rgPeriodLattice T.basis) = x.1)
    (base : Fin (2 * n) → HexCoord)
    (hbase : ∀ j, (base j : HexCoord ⧸ rgPeriodLattice T.basis) = (out j).1)
    (a c₀ c₁ κ ℓ ρ s cGram Λ : ℝ) (hκ : 0 ≤ κ) (hℓ : 0 ≤ ℓ) (hρ : 0 < ρ)
    (hs : 0 < s) (hGram : 0 < cGram) (hΛ : 0 ≤ Λ)
    (hscale : ρ * Real.sqrt s ≤ c₁) (hc : 2 * c₁ ≤ c₀)
    (ha : (2 * κ + ℓ) * Real.sqrt s ≤ a)
    (pivot : (l : Fin (2 * n)) → Fin (l.val + 1))
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ ω z, ‖τ ω z‖ = 1)
    (g : Fin 2 → ℝ × ℝ → ℂ)
    (field : JetLeg × Q[torusFirstStepModePeriodLattice T] → GeneratorSpace d)
    (ζ : ℂ) (hζ : ζ ≠ 0) (read : Algebra d →ₗ[ℂ] ℂ) (B₀ : ℝ) (hB₀ : 0 ≤ B₀)
    (hread : ∀ (m : ℕ) (α : Fin m → JetLeg)
        (x : Fin m → Q[torusFirstStepModePeriodLattice T]),
      ‖read (ExteriorAlgebra.ιMulti ℂ m (fun j => field (α j, x j)))‖ ≤
        B₀ * witnessEndpointBareOutputWeight
          ((-torusFirstStepModeCoordinates v : HexCoord) : Q[torusFirstStepModePeriodLattice T])
          κ ρ s ζ α x)
    (X U : FiniteVolumeJetChart (torusFirstStepModePeriodLattice T))
    (hX : WitnessGridChartBalanced X) (hU : WitnessGridChartBalanced U)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[torusFirstStepModePeriodLattice T] → H) :
    let Γ := torusFirstStepModePeriodLattice T
    let J := finiteVolumeJetBBFUnitPairing Γ τ g s (cGram * s)
    (∀ l m, (∑' z, ‖J (l, z) (m, 0)‖ * finiteVolumeJetBBFLineWeight Γ κ s z) ≤ Λ / s ^ 2) →
    (∀ l m, J l m = ⟪A l, B m⟫_ℂ) →
    (∀ l, ‖A l‖ ≤ 1) → (∀ m, ‖B m‖ ≤ 1) →
    1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cGram / ρ) ≤ 1 →
    Λ * max ‖X‖ ‖U‖ / 2 < 1 →
    let rB := 1 / Real.sqrt cut.cutoff.d.1
    let rW := Real.sqrt cut.cutoff.d.1
    let C (k : ℕ) : ℂ :=
      let P := ∑ root : Fin (k + 1 + 1), ∑ err ∈ Finset.univ.erase root,
        witnessEndpointBareMixedGrouped y rB rW out Y root err τ κ ρ s X U g field
      ((k + 1 + 1).factorial : ℂ)⁻¹ * read (P - grassmannScalarPart d P • 1)
    Summable (fun k => ‖C k‖) ∧ (∑' k, ‖C k‖) ≤ B₀ * ((s ^ 2)⁻¹ *
      (Λ * singleInsertionNorm out a c₀ x Y * ‖X - U‖ / (1 - Λ * max ‖X‖ ‖U‖ / 2))) := by
  intro Γ J hline hgram hA hB hreserve hsmall rB rW C
  let F := Finset.range (2 * d)
  let anchor := ((-torusFirstStepModeCoordinates v : HexCoord) : Q[Γ])
  let mass {k : ℕ} (root err : Fin (k + 1 + 1)) (l : Fin (2 * n))
      (f : Fin (k + 1) → ℕ) : ℝ :=
    if 0 < l.val then
      witnessEndpointBareMixedSelectionMass y rB rW out Y (root.insertNth (l.val - 1) f)
        root err anchor τ g κ ρ s cGram ζ X U
    else 0
  let L (k : ℕ) :=
    ∑ root : Fin (k + 1 + 1), ∑ err ∈ Finset.univ.erase root,
      ∑ l : Fin (2 * n), ∑ f : Fin (k + 1) → {j // j ∈ F}, mass root err l (Subtype.val ∘ f)
  let e : Fin (2 * d) ≃ {j // j ∈ F} :=
    { toFun := fun j => ⟨j.val, Finset.mem_range.mpr j.isLt⟩
      invFun := fun j => ⟨j.val, Finset.mem_range.mp j.property⟩
      left_inv := fun j => Fin.ext rfl
      right_inv := fun j => Subtype.ext rfl }
  let R : Algebra d →ₗ[ℂ] Algebra d :=
    LinearMap.id - (LinearMap.id.smulRight (1 : Algebra d)).comp (grassmannScalarPart d)
  have hR (P : Algebra d) : R P = P - grassmannScalarPart d P • 1 := rfl
  have hpoint (k : ℕ) : ‖C k‖ ≤ B₀ * L k := by
    change ‖((k + 1 + 1).factorial : ℂ)⁻¹ * (read.comp R)
      (∑ root : Fin (k + 1 + 1), ∑ err ∈ Finset.univ.erase root,
        witnessEndpointBareMixedGrouped y rB rW out Y root err τ κ ρ s X U g field)‖ ≤ _
    dsimp only [L]
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun root _ => ?_)
    rw [map_sum, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun err he => ?_)
    rw [witnessEndpoint_bareMixedGrouped_eq_filteredDegreeBlocks y rB rW out Y
      root err (Finset.ne_of_mem_erase he) τ κ ρ s hρ hs X U hX hU g field,
      map_sum, Finset.mul_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [map_sum, Finset.mul_sum]
    refine (norm_sum_le _ _).trans ?_
    let E := Equiv.piCongrRight (fun _ : Fin (k + 1) => e)
    rw [← E.sum_comp (fun f => mass root err l (Subtype.val ∘ f)), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    let degrees : Fin (k + 1 + 1) → ℕ := root.insertNth (l.val - 1) (fun j => (f j).val)
    have hv : (Subtype.val ∘ E f) = fun j => (f j).val := rfl
    rw [hv]
    have hmass : 0 ≤ mass root err l (fun j => (f j).val) := by
      unfold mass
      split_ifs
      · exact witnessEndpoint_bareMixedSelectionMass_nonneg y rB rW out Y _ root err
          anchor τ g κ ρ s cGram hρ hs ζ X U
      · exact le_rfl
    by_cases hf : 0 < l.val ∧ (∀ i, Even (degrees i + 2))
    · rw [ite_eq_left hf, LinearMap.comp_apply, hR]
      simpa only [mass, ite_eq_left hf.1] using
        witnessEndpoint_bareMixedDegreeBlock_readout_le_of_wordBound y rB rW out Y
          degrees hf.2 root err τ g κ ρ s cGram hρ hs hGram X U field anchor ζ read B₀ hread
    · rw [ite_eq_right hf, map_zero, mul_zero, norm_zero]
      exact mul_nonneg hB₀ hmass
  obtain ⟨hL, hbound⟩ := witnessEndpoint_bareMixedPhysicalMass_le_of_anchoredNorm
    y cut out grid p Y hY x v hv base hbase a c₀ c₁ κ ℓ ρ s cGram Λ hκ hℓ hρ hs hGram hΛ
    hscale hc ha pivot F τ hτ g ζ hζ X U A B hline hgram hA hB hreserve hsmall
  have hsum := (hL.mul_left B₀).of_nonneg_of_le (fun k => norm_nonneg (C k)) hpoint
  refine ⟨hsum, (hsum.tsum_le_tsum hpoint (hL.mul_left B₀)).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hbound hB₀

end TiltedIsing.Impl.Transfer
