-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOutputTransport
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFColorSum
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFInputTransport
import TiltedIsing.Impl.RG.JetKernelOneStepWickFormExpansion
import Mathlib.Tactic

/-! # Finite readout of the signed quotient shell coefficients -/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem degreeRows_smul
    (Γ : AddSubgroup (ℤ × ℤ)) (n : ℕ)
    (R : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) (c : ℂ) :
    finiteVolumeJetRowsOfDegree Γ n (fun α x => c * R α x) =
      fun k α x => c * finiteVolumeJetRowsOfDegree Γ n R k α x := by
  funext k α x
  by_cases h : n = k
  · subst k
    simp [finiteVolumeJetRowsOfDegree]
  · simp [finiteVolumeJetRowsOfDegree, h]

private theorem rowPolynomial_smul
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {M : Type*} [Fintype M] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ) (R : FiniteVolumeJetRows Γ) (c : ℂ) :
    finiteVolumeJetRowPolynomial Γ p α q ψ weight (fun k a x => c * R k a x) =
      c • finiteVolumeJetRowPolynomial Γ p α q ψ weight R := by
  simp only [finiteVolumeJetRowPolynomial, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rw [smul_smul]
    congr 1
    have hsymbol :
        finiteVolumeJetRowSymbol Γ (fun k a x => c * R k a x) k (α ∘ a) (q ∘ a) =
          c * finiteVolumeJetRowSymbol Γ R k (α ∘ a) (q ∘ a) := by
      unfold finiteVolumeJetRowSymbol
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      rw [← mul_assoc, ← tsum_mul_left]
      congr 1
      apply tsum_congr
      intro x
      ring
    rw [hsymbol]
    ring
  · rw [smul_zero]

/-- The degree multiplier of a selected output is precisely the
readout on the rescaled surviving generators. A vacuum occurrence
has multiplier one by the same formula. -/
theorem finiteVolumeBBF_rescale_retained_word
    {f d : ℕ} (hf : Even f) (t ζ : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (v : Fin f → GeneratorSpace d) :
    ExteriorAlgebra.ιMulti ℂ f (fun i => t • v i) =
      ζ⁻¹ ^ (f / 2) • ExteriorAlgebra.ιMulti ℂ f v := by
  let m := (ExteriorAlgebra.ιMulti ℂ f (M := GeneratorSpace d)).toMultilinearMap
  have h := m.map_smul_univ (fun _ => t) v
  have he : 2 * (f / 2) = f := by obtain ⟨_, hf⟩ := hf; omega
  have hp : t ^ f = ζ⁻¹ ^ (f / 2) := by
    rw [← ht, ← pow_mul, he]
  change m (fun i => t • v i) = ζ⁻¹ ^ (f / 2) • m v
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hp] using h

private theorem retainedWedge_eq_zero_of_dimension_lt {f d : ℕ} (hf : 2 * d < f)
    (v : Fin f → GeneratorSpace d) : ExteriorAlgebra.ιMulti ℂ f v = 0 := by
  apply (monomialBasis d).repr.injective
  ext U
  rw [map_zero, Finsupp.zero_apply]
  have hU : U.card ≤ 2 * d := by simpa using (Finset.card_le_univ (s := U))
  exact monomialBasis_repr_eq_zero_of_mem_exteriorPower _
    (ExteriorAlgebra.ιMulti_range ℂ f ⟨v, rfl⟩) U (by omega)

/-- A complete input word above the Fourier degree cap vanishes
after summing the signed choices. Both fast and retained fields
factor through the same finite Fourier generator space. -/
theorem finiteVolumeBBFWordPolynomial_eq_zero_of_degree_gt
    {X : Type*} {r n m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (B W : Fin n → Fin m → ℂ) (P : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (words : Fin (r + 1) → List X) (heven : ∀ i, Even (words i).length)
    (black : X → Bool) (b w : X → Fin n)
    (i : Fin (r + 1)) (hi : 2 * m < (words i).length) :
    let M := firstStepGaussianLinearGeneratorMap B W
    let C' : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ∑ a, ∑ b, B i a * C a b * W j b
    let v := fun x => if black x then blackVector (b x) else whiteVector (w x)
    let l := firstTreeInputSlotLabel words
    finiteVolumeBBFWordPolynomial C' (firstTreeInputWordFamily words) (black ∘ l)
      (b ∘ l) (w ∘ l) (P ∘ M ∘ v ∘ l) = 0 := by
  intro M C' v l
  rw [finiteVolumeBBFWordPolynomial_eq_cumulant C' _ (firstTreeInputWordFamily_even words heven)]
  let F : X → GeneratorSpace n × GeneratorSpace d := fun x => (v x, P (M (v x)))
  have hf : firstTreeOriginalFastVectors (black ∘ l) (b ∘ l) (w ∘ l) +
        (fun j => (0, (P ∘ M ∘ v ∘ l) j)) = F ∘ l := by
    funext j
    simp [F, v, firstTreeOriginalFastVectors, Function.comp_def]
  rw [hf]
  let Z := (firstTreeInputWordFamily words).insertion (F ∘ l)
  change gaussianCovarianceJointCumulant C' Z = 0
  have heq := gaussianCovarianceJointCumulant_colourLinear_naturality C B W
    (LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d) Z
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply] at heq
  rw [← heq, ← firstSourceCumulantMultilinear_gaussian]
  apply (firstSourceCumulantMultilinear _).map_coord_zero i
  have hw : Z i = ExteriorAlgebra.ιMulti ℂ (words i).length (F ∘ (words i).get) := by
    rw [show Z i = _ from firstTreeInputWordFamily_insertion words F i,
      ExteriorAlgebra.ιMulti_apply]
    change _ = (List.ofFn ((fun j => ExteriorAlgebra.ι ℂ (F j)) ∘ (words i).get)).prod
    rw [← List.map_ofFn, List.ofFn_get]
  rw [hw, ExteriorAlgebra.map_apply_ιMulti]
  let L := LinearMap.id.prod P
  change ExteriorAlgebra.ιMulti ℂ (words i).length
      (L ∘ (fun j => M (v ((words i).get j)))) = 0
  rw [← ExteriorAlgebra.map_apply_ιMulti, retainedWedge_eq_zero_of_dimension_lt hi, map_zero]

/-- The physical polynomial of the encoded half-scale selected row
carries precisely the logarithmic factorial and the field rescaling.
The signed sum uses the physical covariance with its residual
determinant inside the contraction. -/
theorem finiteVolumeBBFRescaledDatumChart_readout
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (ζ : ℂ) {r q f d : ℕ} (hf : 2 ≤ f)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + f))
    (heven : ∀ i, Even (a.words i).length)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ t i α x, K i α (fun j => x j + t) = K i α x)
    (hcharge : ∀ l m, g l m ≠ 0 →
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (hKbal : ∀ i α x, ¬ InfraredBalancedLabels (fun j => (α j).1) → K i α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cΓ * s : ℝ) : ℂ)
    let M := fun i => ((ρ ^ ((a.words i).length) *
      (Real.sqrt s) ^ ((a.words i).length) : ℝ) : ℂ)
    let out := finiteVolumeBBFRescaledDatumChart Γ τ κ ρ s cΓ hρ hs ζ hf a
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
      (fun i β y => M i * (∏ j, t (β j)) * K i β y)
    finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun v => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v.1, v.2))
      (fun v => ψ v.1 v.2) weight (finiteVolumeJetChartDecode Γ κ ρ (s / 2) out) =
    (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ (f / 2)) •
      ∑ α : Fin f → JetLeg, ∑ x : Fin f → Q[Γ],
        jetKernelOneStepContraction a g
          (fun i β y => ((a.words i).length.factorial : ℂ)⁻¹ * K i β y) α x •
            ExteriorAlgebra.ιMulti ℂ f
              (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i).1 (α i).2 (x i)) := by
  obtain ⟨n, rfl⟩ : ∃ n, f = n + 2 := ⟨f - 2, by omega⟩
  intro τ weight t c M out
  dsimp only [out, finiteVolumeBBFRescaledDatumChart]
  rw [finiteVolumeJetChartOfDegree_decode]
  by_cases hn : n < 2 * d
  · have hrow :
        finiteVolumeBBFRescaledOutput Γ τ ρ s cΓ ζ a
          (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m))
          (fun i β y => M i * (∏ j, t (β j)) * K i β y) =
        fun α x => (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ ((n + 2) / 2)) *
          finiteVolumeBBFSelectedRelativeRow Γ τ (weight n) a g
            (fun i β y => ((a.words i).length.factorial : ℂ)⁻¹ * K i β y) α x := by
      funext α x
      exact finiteVolumeBBFRescaledOutput_eq_selectedRelativeRow Γ τ ρ s cΓ hρ hs hcΓ
        ζ a heven g K α x
    rw [hrow]
    rw [degreeRows_smul, rowPolynomial_smul]
    exact congrArg (_ • ·) (finiteVolumeBBFSelectedRelativeRow_polynomial Γ p θ hθ hn weight
      (div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) a heven g hg
      (fun i β y => ((a.words i).length.factorial : ℂ)⁻¹ * K i β y)
      (fun t i α x => by rw [hK t i α x]) hcharge
      (fun i α x h => by rw [hKbal i α x h, mul_zero]) ψ)
  · have hwedge (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Q[Γ]) :
        ExteriorAlgebra.ιMulti ℂ (n + 2)
          (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i).1 (α i).2 (x i)) = 0 :=
      retainedWedge_eq_zero_of_dimension_lt (by omega) _
    simp only [hwedge, smul_zero, Finset.sum_const_zero]
    unfold finiteVolumeJetRowPolynomial
    apply Finset.sum_eq_zero
    intro k hk
    have hne : n ≠ k := by have := Finset.mem_range.mp hk; omega
    apply Finset.sum_eq_zero
    intro a _
    simp [finiteVolumeJetRowSymbol, finiteVolumeJetRowsOfDegree, hne]

/-- The input to a selected row, in the periodic gauge and with the
unit Gram and derivative rescalings removed. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.quotientPhysicalInput
    {r : ℕ} (a : JetKernelOneStepColorDatum r)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ)
    (u : Fin r → FiniteVolumeJetChart Γ) (i : Fin r)
    (α : Fin (a.family.words i).length → JetLeg) (x : Fin (a.family.words i).length → Q[Γ]) : ℂ :=
  finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (a.degree i) (a.color i)
    (α ∘ Fin.cast (a.length i).symm) (x ∘ Fin.cast (a.length i).symm)

theorem JetKernelOneStepColorDatum.quotientInput_eq_scaled_physical
    {r : ℕ} (a : JetKernelOneStepColorDatum r)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 < s)
    (u : Fin r → FiniteVolumeJetChart Γ) (i : Fin r)
    (α : Fin (a.family.words i).length → JetLeg) (x : Fin (a.family.words i).length → Q[Γ]) :
    a.quotientInput Γ τ κ s u i α x =
      ((ρ ^ (a.family.words i).length * (Real.sqrt s) ^ (a.family.words i).length : ℝ) : ℂ) *
        (∏ j, (s : ℂ) ^ (α j).2.order) * a.quotientPhysicalInput Γ τ κ ρ s u i α x := by
  rw [JetKernelOneStepColorDatum.quotientInput,
    finiteVolumeBBFRescaledInput_eq_scaled_physical Γ τ κ ρ s hρ hs (u i) _ (a.even i)]
  unfold JetKernelOneStepColorDatum.quotientPhysicalInput
  rw [Finset.prod_pow_eq_pow_sum]
  have horder : jetWordOrder (α ∘ Fin.cast (a.length i).symm) = jetWordOrder α := by
    unfold jetWordOrder
    exact (Fin.castOrderIso (a.length i).symm).toEquiv.sum_comp (fun j => (α j).2.order)
  have hscale := congrArg (fun m : ℕ => ((ρ ^ m * (Real.sqrt s) ^ m : ℝ) : ℂ)) (a.length i)
  rw [horder, hscale]
  rfl

/-- The coefficient of an actual site word is the decoded canonical
input evaluated in its word's own color sector. The inverse volume
from the choice of origin cancels exactly. -/
theorem finiteVolumeBBFSiteWordCoefficient_eq_physicalInput
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (κ ρ s : ℝ) (u : FiniteVolumeJetChart Γ)
    {d : ℕ} (i : FiniteVolumeBBFSiteWordIndex Γ d) :
    let k := i.1.val
    let α : Fin (k + 2) → JetLeg := fun j => (i.2.1 j, i.2.2.1 j)
    let x : Fin (k + 2) → Q[Γ] := fun j =>
      (Fin.cons 0 i.2.2.2.1 : Fin (k + 2) → Q[Γ]) j + i.2.2.2.2
    let b := fun j => decide ((α j).1.val % 2 = 0)
    let weight (n : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((n + 2).factorial : ℂ)
    finiteVolumeBBFSiteWordCoefficient Γ τ (finiteVolumeJetChartDecode Γ κ ρ s u) weight i =
      ((k + 2).factorial : ℂ)⁻¹ * finiteVolumeBBFPhysicalInput Γ τ κ ρ s u k b α x := by
  intro k α x b weight
  have hb : jetKernelOneStepWordColorMask b α := by
    intro j
    simp [b]
  have hx (j : Fin (k + 1)) : x j.succ - x 0 = i.2.2.2.1 j := by
    simp [x]
  have hv : (Fintype.card Q[Γ] : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold finiteVolumeBBFSiteWordCoefficient finiteVolumeBBFPhysicalInput
  simp only [ite_eq_left hb, hx, weight]
  have hf : ((k + 2).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfactor : ((Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)) /
      (Fintype.card Q[Γ] : ℂ) = ((k + 2).factorial : ℂ)⁻¹ := by
    field_simp
  rw [hfactor]

/-- The finite signed polynomial of one selected color datum,
including the field and logarithmic normalizations. -/
noncomputable def JetKernelOneStepColorDatum.quotientPhysicalPolynomial
    {r d : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (ζ : ℂ) (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) : Algebra d :=
  let K := a.quotientPhysicalInput Γ τ κ ρ s u
  (((r + 1).factorial : ℂ)⁻¹ * ζ⁻¹ ^ (a.external / 2)) •
    ∑ α : Fin a.external → JetLeg, ∑ x : Fin a.external → Q[Γ],
      jetKernelOneStepContraction a.family g
        (fun i β y => ((a.family.words i).length.factorial : ℂ)⁻¹ * K i β y) α x •
          ExteriorAlgebra.ιMulti ℂ a.external
            (fun i => finiteVolumeBBFSiteField Γ τ ψ (α i).1 (α i).2 (x i))

/-- Read the actual selected color datum on the finite Fourier fields.
Here the input word factorial is reinstated exactly once. -/
theorem JetKernelOneStepColorDatum.quotientChart_readout
    {r d : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (hcharge : ∀ l m, g l m ≠ 0 →
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (hu : ∀ i k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s (u i) k α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cΓ * s : ℝ) : ℂ)
    let out := a.quotientChart Γ τ κ ρ s cΓ hρ hs ζ
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m)) u
    finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun v => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v.1, v.2))
      (fun v => ψ v.1 v.2) weight (finiteVolumeJetChartDecode Γ κ ρ (s / 2) out) =
    a.quotientPhysicalPolynomial Γ τ κ ρ s ζ g u ψ := by
  intro τ weight t c out
  let K := a.quotientPhysicalInput Γ τ κ ρ s u
  have htranslate : ∀ x i α y, K i α (fun j => y j + x) = K i α y := by
    intro x i α y
    unfold K JetKernelOneStepColorDatum.quotientPhysicalInput finiteVolumeBBFPhysicalInput
    simp only [Function.comp_apply, add_sub_add_right_eq_sub]
  have hbalance : ∀ i α x, ¬ InfraredBalancedLabels (fun j => (α j).1) → K i α x = 0 := by
    intro i α x hα
    have hsumb : ¬ InfraredBalancedLabels (fun j => (α (Fin.cast (a.length i).symm j)).1) := by
      intro h
      apply hα
      apply (jetKernelOneStep_balanced_iff_charge α).mpr
      have he := (jetKernelOneStep_balanced_iff_charge (α ∘ Fin.cast (a.length i).symm)).mp h
      rw [← (Fin.castOrderIso (a.length i).symm).toEquiv.sum_comp
        (fun j => jetKernelOneStepColorCharge (α j))]
      exact he
    unfold K JetKernelOneStepColorDatum.quotientPhysicalInput finiteVolumeBBFPhysicalInput
    dsimp only
    split_ifs
    · exact mul_eq_zero_of_left (hu i (a.degree i) (α ∘ Fin.cast (a.length i).symm) hsumb _) _
    · rfl
  have hin :
      a.quotientInput Γ τ κ s u = fun i β y =>
        ((ρ ^ (a.family.words i).length * (Real.sqrt s) ^ (a.family.words i).length : ℝ) : ℂ) *
          (∏ j, t (β j)) * K i β y := by
    funext i β y
    exact a.quotientInput_eq_scaled_physical Γ τ κ ρ s hρ hs u i β y
  dsimp only [out, JetKernelOneStepColorDatum.quotientChart]
  rw [hin]
  exact finiteVolumeBBFRescaledDatumChart_readout Γ p θ hθ κ ρ s cΓ hρ hs hcΓ ζ
    a.nonconstant a.family (fun i => (a.length i).symm ▸ a.even i) g hg K
    htranslate hcharge hbalance ψ

/-- Finite retained subsets may be indexed by their per-vertex
cardinalities and the corresponding fibre of selections. The
equivalence leaves each original word and its occurrence order intact. -/
noncomputable def finiteVolumeBBFRetainedSelectionEquiv {r : ℕ} (f : Fin r → ℕ) :
    ((i : Fin r) → Finset (Fin (f i))) ≃
      Σ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))},
        JetKernelOneStepSelections f e.val where
  toFun S := ⟨⟨fun i => (S i).card, Fintype.mem_piFinset.mpr fun i =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using
      (Finset.card_le_univ (s := S i))))⟩, fun i => ⟨S i, rfl⟩⟩
  invFun S := fun i => (S.2 i).val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e, S⟩
    have h : (⟨fun i => (S i).val.card, Fintype.mem_piFinset.mpr fun i =>
        Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using
          (Finset.card_le_univ (s := (S i).val))))⟩ :
          {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))}) = e :=
      Subtype.ext (funext fun i => (S i).property)
    refine Sigma.ext h ?_
    apply Function.hfunext
    · rfl
    · intro i j hij
      have hij' : i = j := eq_of_heq hij
      subst j
      change HEq (⟨(S i).val, rfl⟩ : {t : Finset (Fin (f i)) // t.card = (S i).val.card}) (S i)
      have hpred (t : Finset (Fin (f i))) : t.card = (S i).val.card ↔ t.card = e.val i := by
        rw [(S i).property]
      exact (Subtype.heq_iff_coe_eq hpred).mpr rfl

private noncomputable def finiteVolumeBBFSlotSelectionsEquiv {r N : ℕ}
    (f : Fin r → ℕ) (slot : (Σ i, Fin (f i)) ≃ Fin N) :
    ((i : Fin r) → Finset (Fin (f i))) ≃ Finset (Fin N) :=
  (show ((i : Fin r) → Finset (Fin (f i))) ≃ Finset (Σ i, Fin (f i)) from
    { toFun := fun S => Finset.univ.sigma S
      invFun := fun S i => Finset.univ.filter (fun j => (⟨i, j⟩ : Σ i, Fin (f i)) ∈ S)
      left_inv := by
        intro S
        funext i
        ext j
        simp
      right_inv := by
        intro S
        ext ⟨i, j⟩
        simp }).trans ((slot.finsetCongr).trans
          { toFun := fun S => Sᶜ
            invFun := fun S => Sᶜ
            left_inv := compl_compl
            right_inv := compl_compl })

/-- Rewrite the BBF polynomial of a complete tuple by the original
retained subset of each word. The role and the signed coefficient
attached to every subset come from the actual BBF polynomial. -/
theorem finiteVolumeBBFWordPolynomial_eq_retained_sum
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N) (f : Fin (r + 1) → ℕ)
    (slot : (Σ i, Fin (f i)) ≃ Fin N)
    (black : Fin N → Bool) (b w : Fin N → Fin m) (v : Fin N → GeneratorSpace d) :
    finiteVolumeBBFWordPolynomial C a black b w v =
      ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))},
        ∑ S : JetKernelOneStepSelections f e.val,
          let role := firstTreeChoiceRole black
            ((Finset.univ.sigma fun i => (S i).val).map slot.toEmbedding)ᶜ
          if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
            finiteVolumeBBFChoicePolynomial C a role h b w v
          else 0 := by
  let term (S : Finset (Fin N)) :=
    let role := firstTreeChoiceRole black S
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C a role h b w v
    else 0
  change (∑ S, term S) = _
  rw [← (finiteVolumeBBFSlotSelectionsEquiv f slot).sum_comp term,
    ← (finiteVolumeBBFRetainedSelectionEquiv f).symm.sum_comp
      (fun S => term (finiteVolumeBBFSlotSelectionsEquiv f slot S)),
    Fintype.sum_sigma]
  rfl

/-- The canonical color selection uses the original BBF role.
The BBF choice is the complement of the retained set because its
choice variable lists exactly the fast occurrences. -/
theorem finiteVolumeBBF_choiceRole_eq_inputRole
    {r : ℕ} {f e : Fin r → ℕ} (S : JetKernelOneStepSelections f e)
    (a : (i : Fin r) → Fin (f i) → JetLeg) :
    let slot := jetKernelOneStepInputEnum f
    let black := fun j => decide ((a (slot.symm j).1 (slot.symm j).2).1.val % 2 = 0)
    firstTreeChoiceRole black ((Finset.univ.sigma fun i => (S i).val).map slot.toEmbedding)ᶜ =
      jetKernelOneStepInputRole S a := by
  intro slot black
  funext j
  obtain ⟨⟨i, k⟩, rfl⟩ := slot.surjective j
  have hslot : slot.symm (slot ⟨i, k⟩) = ⟨i, k⟩ := slot.symm_apply_apply _
  have hmem : slot ⟨i, k⟩ ∈
      (Finset.univ.sigma fun i => (S i).val).map slot.toEmbedding ↔ k ∈ (S i).val := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, ha, hb⟩
      have h : a = ⟨i, k⟩ := slot.injective hb
      subst a
      simpa using ha
    · intro h
      exact ⟨⟨i, k⟩, by simpa using h, rfl⟩
  have hv : jetKernelOneStepInputRole S a (slot ⟨i, k⟩) =
      (if k ∈ (S i).val then FirstTreeFieldRole.external
        else if (a i k).1.val % 2 = 0 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) := by
    unfold jetKernelOneStepInputRole
    change (if (slot.symm (slot ⟨i, k⟩)).2 ∈ (S (slot.symm (slot ⟨i, k⟩)).1).val then
      FirstTreeFieldRole.external else if (a (slot.symm (slot ⟨i, k⟩)).1
        (slot.symm (slot ⟨i, k⟩)).2).1.val % 2 = 0 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) = _
    rw [hslot]
  have hb : black (slot ⟨i, k⟩) = decide ((a i k).1.val % 2 = 0) := by
    change decide ((a (slot.symm (slot ⟨i, k⟩)).1 (slot.symm (slot ⟨i, k⟩)).2).1.val %
      2 = 0) = _
    rw [hslot]
  rw [hv]
  simp only [firstTreeChoiceRole, Finset.mem_compl, hmem, hb, decide_eq_true_eq]
  by_cases h : k ∈ (S i).val <;> simp [h]

/-- Inside a color sector its representative labels induce the same
fast/retained role as the physical labels. The change of coordinates
therefore uses the identical signed occurrence family. -/
theorem finiteVolumeBBF_inputRole_eq_of_color
    {r : ℕ} {f e : Fin r → ℕ} (S : JetKernelOneStepSelections f e)
    (a : (i : Fin r) → Fin (f i) → JetLeg)
    (b : (i : Fin r) → Fin (f i) → Bool)
    (hb : ∀ i j, decide ((a i j).1.val % 2 = 0) = b i j) :
    jetKernelOneStepInputRole S a =
      jetKernelOneStepInputRole S (fun i j => jetKernelOneStepColorRepresentative (b i j)) := by
  funext j
  let v := (jetKernelOneStepInputEnum f).symm j
  have hv := hb v.1 v.2
  change (if v.2 ∈ (S v.1).val then FirstTreeFieldRole.external
    else if (a v.1 v.2).1.val % 2 = 0 then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite) =
    (if v.2 ∈ (S v.1).val then FirstTreeFieldRole.external
    else if (jetKernelOneStepColorRepresentative (b v.1 v.2)).1.val % 2 = 0
      then FirstTreeFieldRole.fastBlack else FirstTreeFieldRole.fastWhite)
  rw [← hv]
  by_cases h : (a v.1 v.2).1.val % 2 = 0 <;>
    simp [h, jetKernelOneStepColorRepresentative]

/-- At fixed input degrees, exchanging the sums over coordinates and
retained subsets and inserting the disjoint color partition is a
finite signed reindexing. The weight may be the exterior polynomial
with its covariance signs. -/
theorem finiteVolumeBBF_sum_retained_color
    {r : ℕ} (f : Fin r → ℕ) {Y E : Type*} [Fintype Y] [AddCommMonoid E]
    (color : Y → (i : Fin r) → Fin (f i) → Bool)
    (term : ((i : Fin r) → Finset (Fin (f i))) → Y → E) :
    (∑ y : Y, ∑ S : (i : Fin r) → Finset (Fin (f i)), term S y) =
      ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 1))},
        ∑ S : JetKernelOneStepSelections f e.val,
          ∑ b : (i : Fin r) → Fin (f i) → Bool,
            ∑ y : Y, if color y = b then term (fun i => (S i).val) y else 0 := by
  rw [Finset.sum_comm, ← (finiteVolumeBBFRetainedSelectionEquiv f).symm.sum_comp
    (fun S => ∑ y, term S y), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp [finiteVolumeBBFRetainedSelectionEquiv]

/-- Recover each absolute occurrence position from the relative row
and its origin. The inverse uses the zeroth occurrence as origin. -/
@[expose] noncomputable def finiteVolumeBBFSiteWordCoordinates
    (Γ : AddSubgroup (ℤ × ℤ)) (k : ℕ) :
    ((Fin (k + 2) → Fin 4) × (Fin (k + 2) → JetMultiIndex) ×
      (Fin (k + 1) → Q[Γ]) × Q[Γ]) ≃
      (Fin (k + 2) → JetLeg × Q[Γ]) where
  toFun x j := ((x.1 j, x.2.1 j), (Fin.cons 0 x.2.2.1 : Fin (k + 2) → Q[Γ]) j + x.2.2.2)
  invFun y := (fun j => (y j).1.1, fun j => (y j).1.2,
    fun j => (y j.succ).2 - (y 0).2, (y 0).2)
  left_inv := by
    rintro ⟨α, m, x, t⟩
    simp
  right_inv := by
    intro y
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp

/-- The finite site-word tuple, with one retained subset at each
vertex, is indexed by input degrees, retained degrees and subsets,
and the complete assignment of labels and absolute positions. -/
noncomputable def finiteVolumeBBFSiteWordSelectionEquiv
    (Γ : AddSubgroup (ℤ × ℤ)) (d r : ℕ) :
    (Σ p : Fin r → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin r) → Finset (Fin ((p i).1.val + 2))) ≃
    (Σ f : Fin r → Fin (2 * d),
      (Σ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))},
        JetKernelOneStepSelections (fun i => (f i).val + 2) e.val) ×
        ((i : Fin r) → Fin ((f i).val + 2) → JetLeg × Q[Γ])) :=
  (show (Σ p : Fin r → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin r) → Finset (Fin ((p i).1.val + 2))) ≃
    (Σ f : Fin r → Fin (2 * d),
      ((i : Fin r) → Finset (Fin ((f i).val + 2))) ×
        ((i : Fin r) → Fin ((f i).val + 2) → JetLeg × Q[Γ])) from
    { toFun := fun ⟨p, S⟩ =>
        ⟨fun i => (p i).1, S, fun i => finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2⟩
      invFun := fun ⟨f, S, y⟩ =>
        ⟨fun i => ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩, S⟩
      left_inv := by
        rintro ⟨p, S⟩
        change (⟨fun i => ⟨(p i).1,
          (finiteVolumeBBFSiteWordCoordinates Γ _).symm
            (finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2)⟩, S⟩ :
          Σ p : Fin r → FiniteVolumeBBFSiteWordIndex Γ d,
            (i : Fin r) → Finset (Fin ((p i).1.val + 2))) = ⟨p, S⟩
        refine Sigma.ext (funext fun i => ?_) HEq.rfl
        exact congrArg (Sigma.mk (p i).1)
          ((finiteVolumeBBFSiteWordCoordinates Γ _).symm_apply_apply (p i).2)
      right_inv := by
        rintro ⟨f, S, y⟩
        simp only [Equiv.apply_symm_apply] }).trans
    (Equiv.sigmaCongrRight fun f =>
      (finiteVolumeBBFRetainedSelectionEquiv (fun i => (f i).val + 2)).prodCongr (Equiv.refl _))

/-- The inverse reindexing recovers each original word and its retained subset. -/
theorem finiteVolumeBBFSiteWordSelectionEquiv_symm_apply
    (Γ : AddSubgroup (ℤ × ℤ)) (d r : ℕ) (f : Fin r → Fin (2 * d))
    (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))})
    (S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val)
    (y : (i : Fin r) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :
    (finiteVolumeBBFSiteWordSelectionEquiv Γ d r).symm ⟨f, ⟨e, S⟩, y⟩ =
      ⟨fun i => ⟨f i, (finiteVolumeBBFSiteWordCoordinates Γ _).symm (y i)⟩,
        fun i => (S i).val⟩ := by
  unfold finiteVolumeBBFSiteWordSelectionEquiv
  rfl

/-- The same index, with each coordinate assignment in exactly its
own color fiber. Retained degree zero still occurs in this sum. -/
theorem finiteVolumeBBF_sum_siteWordSelections
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (d r : ℕ)
    {E : Type*} [AddCommMonoid E]
    (term : (Σ p : Fin r → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin r) → Finset (Fin ((p i).1.val + 2))) → E) :
    (∑ t, term t) =
      ∑ f : Fin r → Fin (2 * d),
        ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))},
          ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
            ∑ b : (i : Fin r) → Fin ((f i).val + 2) → Bool,
              ∑ y : {y : (i : Fin r) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                  (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b},
                term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d r).symm
                  ⟨f, ⟨e, S⟩, y.val⟩) := by
  rw [← (finiteVolumeBBFSiteWordSelectionEquiv Γ d r).symm.sum_comp term,
    Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro f _
  rw [Fintype.sum_prod_type, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro e _
  apply Finset.sum_congr rfl
  intro S _
  let color (y : (i : Fin r) → Fin ((f i).val + 2) → JetLeg × Q[Γ]) :=
    fun i j => decide ((y i j).1.1.val % 2 = 0)
  rw [← (Equiv.sigmaFiberEquiv color).sum_comp (fun y =>
    term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d r).symm ⟨f, ⟨e, S⟩, y⟩)),
    Fintype.sum_sigma]
  rfl

/-- A balanced selection with even input degrees has either the
empty retained word or a color in the nonconstant chart fiber. -/
theorem finiteVolumeBBF_balancedColor_vacuum_or_chart
    {r : ℕ} (f e : Fin r → ℕ)
    (S : JetKernelOneStepSelections (fun i => f i + 2) e)
    (b : (i : Fin r) → Fin (f i + 2) → Bool)
    (heven : ∀ i, Even (f i + 2))
    (hbal : firstTreeRoleCount (jetKernelOneStepInputRole S
      (fun i j => jetKernelOneStepColorRepresentative (b i j))) .fastWhite =
      firstTreeRoleCount (jetKernelOneStepInputRole S
        (fun i j => jetKernelOneStepColorRepresentative (b i j))) .fastBlack) :
    (∑ i, e i) = 0 ∨ ∃ c : JetKernelOneStepColorFiber f e S, c.val = b := by
  let a := fun i j => jetKernelOneStepColorRepresentative (b i j)
  let role := jetKernelOneStepInputRole S a
  change firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack at hbal
  have hc := Fintype.card_congr (firstTreeBalancedRoleEnum role hbal)
  rw [Fintype.card_fin, Fintype.card_fin] at hc
  have hcard : Fintype.card (JetKernelOneStepInputSlots (fun i => f i + 2)) =
      ∑ i, (f i + 2) := by simp only [Fintype.card_sigma, Fintype.card_fin]
  have hc := hc.trans hcard
  have hext : firstTreeRoleCount role .external = ∑ i, e i :=
    jetKernelOneStepInputRole_external_count S a
  rw [hext] at hc
  choose k hk using heven
  have hsum : (∑ i, (f i + 2)) = (∑ i, k i) + ∑ i, k i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => hk i)
  rw [hsum] at hc
  by_cases hz : (∑ i, e i) = 0
  · exact Or.inl hz
  · refine Or.inr ⟨⟨b, hbal, ?_, fun i => ⟨k i, hk i⟩⟩, rfl⟩
    change 2 ≤ firstTreeRoleCount role .external
    rw [hext]
    omega

/-- With no retained occurrences the selected exterior polynomial is
its scalar coefficient times the unit. -/
theorem finiteVolumeBBFChoicePolynomial_eq_vacuum
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (v : Fin N → GeneratorSpace d)
    (hf : firstTreeRoleCount role .external = 0) :
    finiteVolumeBBFChoicePolynomial C a role h b w v =
      grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C a role h b w v) • 1 := by
  have hw (n : ℕ) (hn : n = 0) (u : Fin n → GeneratorSpace d) :
      ExteriorAlgebra.ιMulti ℂ n u = 1 := by
    subst n
    exact ExteriorAlgebra.ιMulti_zero_apply u
  simp only [finiteVolumeBBFChoicePolynomial, hw _ hf, grassmannScalarPart_eq_augmentation,
    AlgHom.toLinearMap_apply, map_smul, map_one, smul_eq_mul, mul_one]

/-- Changing the enumeration of complete occurrence slots preserves
the signed word polynomial because the ordered vertex insertions agree. -/
theorem finiteVolumeBBFWordPolynomial_ofFn
    {L : Type*} {r m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (f : Fin (r + 1) → ℕ) (hf : ∀ i, Even (f i))
    (y : (i : Fin (r + 1)) → Fin (f i) → L)
    (black : L → Bool) (b w : L → Fin m) (v : L → GeneratorSpace d) :
    let word := fun i => List.ofFn (y i)
    let label := firstTreeInputSlotLabel word
    let slot := (jetKernelOneStepInputEnum f).symm
    let coord := fun j => y (slot j).1 (slot j).2
    finiteVolumeBBFWordPolynomial C (firstTreeInputWordFamily word)
      (black ∘ label) (b ∘ label) (w ∘ label) (v ∘ label) =
    finiteVolumeBBFWordPolynomial C (jetKernelOneStepInputFamily f)
      (black ∘ coord) (b ∘ coord) (w ∘ coord) (v ∘ coord) := by
  intro word label slot coord
  have hword : ∀ i, Even ((word i).length) := fun i => by simpa [word] using hf i
  rw [finiteVolumeBBFWordPolynomial_eq_cumulant C _ (firstTreeInputWordFamily_even word hword),
    finiteVolumeBBFWordPolynomial_eq_cumulant C _ (fun i => by
      simpa [jetKernelOneStepInputFamily, jetKernelOneStepInputWords] using hf i)]
  let field := fun l =>
    (if black l then blackVector (b l) else whiteVector (w l), v l)
  congr 1
  funext i
  have hfield {N : ℕ} (l : Fin N → L) :
      firstTreeOriginalFastVectors (black ∘ l) (b ∘ l) (w ∘ l) +
        (fun j => (0, (v ∘ l) j)) = field ∘ l := by
    funext j
    simp [firstTreeOriginalFastVectors, field, Function.comp_def]
  rw [hfield, hfield, firstTreeInputWordFamily_insertion]
  simp only [word, GaussianOccurrenceFamily.insertion, jetKernelOneStepInputFamily,
    jetKernelOneStepInputWords, coord, slot, Function.comp_def, List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  rw [(jetKernelOneStepInputEnum f).symm_apply_apply ⟨i, j⟩]

/-- The signed summand at one complete site-word tuple and its original
retained occurrence sets. -/
@[expose] noncomputable def finiteVolumeBBFSiteSelectionTerm
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    {r m d j : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j)
    (t : Σ p : Fin (r + 1) → FiniteVolumeBBFSiteWordIndex Γ d,
      (i : Fin (r + 1)) → Finset (Fin ((p i).1.val + 2))) : Algebra j :=
  let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
  let c := finiteVolumeBBFSiteWordCoefficient Γ τ K weight (d := d)
  let f := fun i => (t.1 i).1.val + 2
  let slot := jetKernelOneStepInputEnum f
  let y := fun i => finiteVolumeBBFSiteWordCoordinates Γ _ (t.1 i).2
  let coord := fun k => y (slot.symm k).1 (slot.symm k).2
  let role := firstTreeChoiceRole (black ∘ coord)
    ((Finset.univ.sigma t.2).map slot.toEmbedding)ᶜ
  (((r + 1).factorial : ℂ)⁻¹ * ∏ i, c (t.1 i)) •
    if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
      finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily f) role h
        (b ∘ coord) (w ∘ coord) (v ∘ coord)
    else 0

/-- The actual finite order polynomial uses the same retained
subsets of the original complete site words as the chart. The fast
choices keep their signed BBF polynomials, including the empty wedge. -/
theorem finiteVolumeBBFOrderPolynomial_eq_siteWordSelections
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (twist : Fin 2 → AddChar (ℤ × ℤ) ℂ) (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    (hK : ∀ k (α : Fin (k + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (k + 2) → JetMultiIndex) x, K k (fun i => (α i, m i)) x = 0)
    {m d j : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m) (v : JetLeg × Q[Γ] → GeneratorSpace j)
    (r : ℕ) :
    let black := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let c := finiteVolumeBBFSiteWordCoefficient Γ twist K weight (d := d)
    let term := finiteVolumeBBFSiteSelectionTerm Γ twist weight K (r := r) (d := d) C b w v
    finiteVolumeBBFOrderPolynomial C (finiteVolumeBBFSiteWord (d := d)) c black b w v r =
      ∑ f : Fin (r + 1) → Fin (2 * d),
        ∑ e : {e // e ∈ Fintype.piFinset (fun i => Finset.range ((f i).val + 2 + 1))},
          ∑ S : JetKernelOneStepSelections (fun i => (f i).val + 2) e.val,
            ∑ b' : (i : Fin (r + 1)) → Fin ((f i).val + 2) → Bool,
              ∑ y : {y : (i : Fin (r + 1)) → Fin ((f i).val + 2) → JetLeg × Q[Γ] //
                  (fun i j => decide ((y i j).1.1.val % 2 = 0)) = b'},
                term ((finiteVolumeBBFSiteWordSelectionEquiv Γ d (r + 1)).symm
                  ⟨f, ⟨e, S⟩, y.val⟩) := by
  intro black c term
  rw [← finiteVolumeBBF_sum_siteWordSelections Γ d (r + 1) term]
  rw [finiteVolumeBBFOrderPolynomial, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro p _
  let f := fun i => (p i).1.val + 2
  let y := fun i => finiteVolumeBBFSiteWordCoordinates Γ _ (p i).2
  by_cases he : ∀ i, Even (f i)
  · have hword : finiteVolumeBBFSiteWord (Γ := Γ) ∘ p = fun i => List.ofFn (y i) := by
      funext i
      exact ite_eq_left (he i)
    dsimp only
    rw [hword, finiteVolumeBBFWordPolynomial_ofFn C f he y black b w v, smul_smul]
    rw [finiteVolumeBBFWordPolynomial_eq_retained_sum C _ f (jetKernelOneStepInputEnum f),
      Finset.smul_sum]
    rw [← (finiteVolumeBBFRetainedSelectionEquiv f).symm.sum_comp (fun S => term ⟨p, S⟩),
      Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.smul_sum]
    rfl
  · push Not at he
    obtain ⟨i, hi⟩ := he
    have hnot : ¬ InfraredBalancedLabels (p i).2.1 := by
      intro h
      obtain ⟨n, hn⟩ := infraredBalancedLabels_even _ h
      exact hi ⟨n, by dsimp [f]; omega⟩
    have hz : c (p i) = 0 := by
      simp [c, finiteVolumeBBFSiteWordCoefficient, hK _ _ hnot]
    have hp : (∏ j, c (p j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hp' : (∏ j, finiteVolumeBBFSiteWordCoefficient Γ twist K weight (p j)) = 0 := hp
    simp [term, finiteVolumeBBFSiteSelectionTerm, hp, hp']

set_option backward.isDefEq.respectTransparency false in
/-- At a fixed canonical selection the sum of its signed choice
polynomials is the selected contraction. Its coordinate bijection
uses the same ordered complete words as the chart. -/
theorem JetKernelOneStepColorDatum.sum_choicePolynomial_eq_contraction
    {r m d : ℕ} {L X : Type*} [Fintype L] [Fintype X]
    (a : JetKernelOneStepColorDatum (r + 1))
    (C : Matrix (Fin m) (Fin m) ℂ) (b w : L × X → Fin m) (v : L × X → GeneratorSpace d)
    (K : (i : Fin (r + 1)) → (Fin (a.family.words i).length → L) →
      (Fin (a.family.words i).length → X) → ℂ) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    (∑ y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → L × X,
      let coord := fun k => y (slot.symm k).1 (slot.symm k).2
      (∏ i, K i (fun j => (y i (Fin.cast (a.length i) j)).1)
          (fun j => (y i (Fin.cast (a.length i) j)).2)) •
        finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily (fun i => a.degree i + 2))
          role a.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord)) =
      ∑ α : Fin a.external → L, ∑ x : Fin a.external → X,
        jetKernelOneStepContraction a.family (fun l z => C (b l) (w z)) K α x •
          ExteriorAlgebra.ιMulti ℂ a.external (fun j => v (α j, x j)) := by
  intro slot role
  let σ := firstTreeBalancedRoleEnum role a.balanced
  let q := firstTreeRoleCount role .fastBlack
  let n := firstTreeRoleCount role .external
  let E : ((i : Fin (r + 1)) → Fin (a.degree i + 2) → L × X) ≃
      (Fin (q + q + n) → L × X) :=
    { toFun := fun y j => y (slot.symm (σ j)).1 (slot.symm (σ j)).2
      invFun := fun z i j => z (σ.symm (slot ⟨i, j⟩))
      left_inv := by
        intro y
        funext i j
        change (fun p : JetKernelOneStepInputSlots _ => y p.1 p.2)
          (slot.symm (σ (σ.symm (slot ⟨i, j⟩)))) = y i j
        rw [σ.apply_symm_apply, slot.symm_apply_apply]
      right_inv := by
        intro z
        funext j
        change z (σ.symm (slot (slot.symm (σ j)))) = z j
        rw [slot.apply_symm_apply]
        exact congrArg z (σ.symm_apply_apply j) }
  have hword (i : Fin (r + 1)) (j : Fin (a.family.words i).length) :
      (a.family.words i).get j = σ.symm (slot ⟨i, Fin.cast (a.length i) j⟩) := by
    simp only [JetKernelOneStepColorDatum.family, jetKernelOneStepColorFamily,
      firstTreeOccurrenceRelabel, jetKernelOneStepInputFamily,
      jetKernelOneStepInputWords, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn]
    rfl
  let P (z : Fin (q + q + n) → L × X) :=
    (jetKernelOneStepInputProduct a.family K z *
      renormalizedVertexCumulant a.family
        (jetKernelOneStepCovariance (fun l z => C (b l) (w z)) (fun j => z (Fin.castAdd n j)))) •
      ExteriorAlgebra.ιMulti ℂ n (fun j => v (z (Fin.natAdd (q + q) j)))
  calc
    _ = ∑ z, P z := by
      rw [← E.symm.sum_comp]
      apply Finset.sum_congr rfl
      intro z _
      simp only [P, finiteVolumeBBFChoicePolynomial, Function.comp_apply]
      rw [renormalizedVertexCumulant_eq_forest a.family
        (fun i => (a.length i).symm ▸ a.even i), mul_smul]
      have hz (j : Fin (q + q + n)) :
          E.symm z (slot.symm (σ j)).1 (slot.symm (σ j)).2 = z j := by
        exact congrFun (E.apply_symm_apply z) j
      dsimp only [σ] at hz
      simp only [hz]
      rw [show (∏ i, K i (fun j => (E.symm z i (Fin.cast (a.length i) j)).1)
            (fun j => (E.symm z i (Fin.cast (a.length i) j)).2)) =
          jetKernelOneStepInputProduct a.family K z by
        simp only [jetKernelOneStepInputProduct, hword]
        rfl]
      rfl
    _ = _ := by
      rw [← (jetWickExternalEquiv (q := q) (n := n)).sum_comp P, Fintype.sum_prod_type,
        Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro α _
      apply Finset.sum_congr rfl
      intro x _
      simp only [jetKernelOneStepContraction, tsum_fintype, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro z _
      simp only [P, jetWickExternalEquiv, Equiv.coe_fn_mk, jetKernelOneStepOccurrences,
        Fin.append_left, Fin.append_right]
      rfl

set_option backward.isDefEq.respectTransparency false in
/-- The physical polynomial of one chart selection is its original
choice sum with the input, logarithm and field normalizations. Colors
are imposed in the input coefficient, so labels outside the sector
have zero weight. -/
theorem JetKernelOneStepColorDatum.quotientPhysicalPolynomial_eq_choiceSum
    {r m d : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ)
    (κ ρ s : ℝ) (ζ t : ℂ) (ht : t ^ 2 = ζ⁻¹)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (b w : JetLeg × Q[Γ] → Fin m)
    (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let slot := jetKernelOneStepInputEnum (fun i => a.degree i + 2)
    let role := jetKernelOneStepInputRole a.selection
      (fun i j => jetKernelOneStepColorRepresentative (a.color i j))
    let v := fun l : JetLeg × Q[Γ] =>
      t • finiteVolumeBBFSiteField Γ τ ψ l.1.1 l.1.2 l.2
    a.quotientPhysicalPolynomial Γ τ κ ρ s ζ (fun l z => C (b l) (w z)) u ψ =
      (((r + 1).factorial : ℂ)⁻¹) •
        ∑ y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × Q[Γ],
          let coord := fun k => y (slot.symm k).1 (slot.symm k).2
          (∏ i, ((a.degree i + 2).factorial : ℂ)⁻¹ *
            finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (a.degree i) (a.color i)
              (fun j => (y i j).1) (fun j => (y i j).2)) •
          finiteVolumeBBFChoicePolynomial C (jetKernelOneStepInputFamily
            (fun i => a.degree i + 2)) role a.balanced (b ∘ coord) (w ∘ coord) (v ∘ coord) := by
  intro slot role v
  let K := fun i β z =>
    ((a.family.words i).length.factorial : ℂ)⁻¹ * a.quotientPhysicalInput Γ τ κ ρ s u i β z
  have hinput (y : (i : Fin (r + 1)) → Fin (a.degree i + 2) → JetLeg × Q[Γ]) (i : Fin (r + 1)) :
      K i (fun j => (y i (Fin.cast (a.length i) j)).1)
        (fun j => (y i (Fin.cast (a.length i) j)).2) =
        ((a.degree i + 2).factorial : ℂ)⁻¹ *
          finiteVolumeBBFPhysicalInput Γ τ κ ρ s (u i) (a.degree i) (a.color i)
            (fun j => (y i j).1) (fun j => (y i j).2) := by
    dsimp only [K, JetKernelOneStepColorDatum.quotientPhysicalInput, Function.comp_apply]
    exact congrArg (fun n : ℕ => (n.factorial : ℂ)⁻¹ * _)
      (a.length i)
  have h := a.sum_choicePolynomial_eq_contraction C b w v K
  dsimp only at h
  simp_rw [hinput] at h
  rw [h]
  unfold JetKernelOneStepColorDatum.quotientPhysicalPolynomial
  dsimp only [v]
  have hword (α : Fin a.external → JetLeg) (x : Fin a.external → Q[Γ]) :
      ExteriorAlgebra.ιMulti ℂ a.external
          (fun j => t • finiteVolumeBBFSiteField Γ τ ψ (α j).1 (α j).2 (x j)) =
        ζ⁻¹ ^ (a.external / 2) • ExteriorAlgebra.ιMulti ℂ a.external
          (fun j => finiteVolumeBBFSiteField Γ τ ψ (α j).1 (α j).2 (x j)) :=
    finiteVolumeBBF_rescale_retained_word a.external_even t ζ ht _
  simp only [hword, Finset.smul_sum, ← mul_smul, K]
  apply Finset.sum_congr rfl
  intro α _
  apply Finset.sum_congr rfl
  intro x _
  congr 1
  ring

/-- The finite exterior polynomial of the assembled quotient chart
is the sum of the exterior polynomials of its selected rows. -/
theorem finiteVolumeBBFCanonicalChart_polynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] (κ ρ s : ℝ)
    {M ι : Type*} [Fintype M] [Fintype ι] {d : ℕ}
    (p : Fin 2 → ℝ × ℝ) (α : M → Fin 4) (q : M → ℝ × ℝ)
    (ψ : M → GeneratorSpace d) (weight : ℕ → ℂ)
    (T : ι → FiniteVolumeJetChart Γ) :
    let read := fun u => finiteVolumeJetRowPolynomial Γ p α q ψ weight
      (finiteVolumeJetChartDecode Γ κ ρ s u)
    read (finiteVolumeBBFCanonicalChart Γ T) = ∑ i, read (T i) := by
  intro read
  apply (monomialBasis d).repr.injective
  ext U
  simp only [← Module.Basis.coord_apply]
  let L := finiteVolumeJetChartCoefficientCLM Γ κ ρ s p α q ψ weight LinearMap.id U
  have hread (u : FiniteVolumeJetChart Γ) : (monomialBasis d).coord U (read u) = L u := by
    simp only [L, read, finiteVolumeJetChartCoefficientCLM_apply,
      ExteriorAlgebra.map_id, AlgHom.id_apply]
  rw [map_sum, hread, finiteVolumeBBFCanonicalChart]
  simp only [hread, map_sum]

/-- At fixed input degrees the actual assembled chart reads out as the
finite sum of its physical signed selection polynomials. In particular
the calculation uses the same chart that enters the branching bound. -/
theorem finiteVolumeBBFColorChartSum_polynomial
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (κ ρ s cΓ : ℝ) (hρ : 0 < ρ) (hs : 0 < s) (hcΓ : 0 < cΓ) (ζ : ℂ)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (hcharge : ∀ l m, g l m ≠ 0 →
      jetKernelOneStepColorCharge l.1 + jetKernelOneStepColorCharge m.1 = 0)
    {r d : ℕ} (f : Fin (r + 1) → ℕ) (u : Fin (r + 1) → FiniteVolumeJetChart Γ)
    (hu : ∀ i k (α : Fin (k + 2) → JetLeg), ¬ InfraredBalancedLabels (fun j => (α j).1) →
      ∀ x, finiteVolumeJetChartDecode Γ κ ρ s (u i) k α x = 0)
    (ψ : Fin 4 → AddChar Q[Γ] ℂ → GeneratorSpace d) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let weight (k : ℕ) : ℂ := (Fintype.card Q[Γ] : ℂ) / ((k + 2).factorial : ℂ)
    let t := fun l : JetLeg => (s : ℂ) ^ l.2.order
    let c := ((cΓ * s : ℝ) : ℂ)
    let out := finiteVolumeBBFColorChartSum Γ τ κ ρ s cΓ hρ hs ζ
      (fun l m => c⁻¹ * ((t l.1)⁻¹ * (t m.1)⁻¹ * g l m)) f u
    finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun v => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v.1, v.2))
      (fun v => ψ v.1 v.2) weight (finiteVolumeJetChartDecode Γ κ ρ (s / 2) out) =
    ∑ i : Σ (e : {e // e ∈ Fintype.piFinset (fun i => Finset.range (f i + 2 + 1))})
        (S : JetKernelOneStepSelections (fun i => f i + 2) e.val),
        JetKernelOneStepColorFiber f e.val S,
      (jetKernelOneStepDatumOfFiber (by omega) f i.1.val i.2.1 i.2.2).quotientPhysicalPolynomial
        Γ τ κ ρ s ζ g u ψ := by
  intro τ weight t c out
  dsimp only [out, finiteVolumeBBFColorChartSum]
  refine (finiteVolumeBBFCanonicalChart_polynomial Γ κ ρ (s / 2)
    (M := Fin 4 × AddChar Q[Γ] ℂ) p Prod.fst
    (fun v => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor v.1, v.2))
    (fun v => ψ v.1 v.2) weight _).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  exact (jetKernelOneStepDatumOfFiber (by omega) f i.1.val i.2.1 i.2.2).quotientChart_readout
    Γ p θ hθ κ ρ s cΓ hρ hs hcΓ ζ g hg hcharge u hu ψ

/-- Read the complete finite sum at one branching order after adding
the empty-word scalar and applying a prescribed linear subtraction.
The only input identity is on individual signed selections. -/
theorem finiteVolumeBBFCanonicalChart_readout_of_selections
    (Γ : AddSubgroup (ℤ × ℤ)) {ι E : Type*} [Fintype ι]
    [AddCommGroup E] [Module ℂ E] {d : ℕ}
    (T : ι → FiniteVolumeJetChart Γ) (readChart : FiniteVolumeJetChart Γ →ₗ[ℂ] E)
    (read : Algebra d →ₗ[ℂ] E) (term : ι → Algebra d)
    (vacuum : ℂ) (loc : Algebra d)
    (hterm : ∀ i, readChart (T i) = read (term i)) :
    readChart (finiteVolumeBBFCanonicalChart Γ T) + read (vacuum • (1 : Algebra d) - loc) =
      read ((∑ i, term i) + vacuum • (1 : Algebra d) - loc) := by
  rw [finiteVolumeBBFCanonicalChart_readout, add_sub_assoc, map_add, map_sum]
  exact congrArg (fun x => x + read (vacuum • (1 : Algebra d) - loc))
    (Finset.sum_congr rfl fun i _ => hterm i)

/-- Apply the finite equality to the actual shifted-grid log coefficient.
The reindexing premise is an equality of finite sums of exterior
polynomials in the selected physical convention. -/
theorem finiteVolumeBBFCanonicalChart_readout_eq_log_of_reindex
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (hθ : ∀ x, ‖θ x‖ = 1)
    (g : Fin 2 → (ℝ × ℝ) → ℂ) {d n e : ℕ}
    (grid : Fin d ≃ FiniteVolumeBBFGrid Γ) (site : Fin n ≃ FiniteVolumeBBFGridLeg Γ)
    (P : GeneratorSpace d →ₗ[ℂ] GeneratorSpace e)
    (weight : ℕ → ℂ) (K : FiniteVolumeJetRows Γ)
    (hK : ∀ k (α : Fin (k + 2) → Fin 4), ¬ InfraredBalancedLabels α →
      ∀ (m : Fin (k + 2) → JetMultiIndex) x, K k (fun i => (α i, m i)) x = 0)
    (r : ℕ) {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E]
    (T : ι → FiniteVolumeJetChart Γ) (readChart : FiniteVolumeJetChart Γ →ₗ[ℂ] E)
    (read : Algebra e →ₗ[ℂ] E) (term : ι → Algebra e) (vacuum : ℂ) (loc : Algebra e)
    (hterm : ∀ i, readChart (T i) = read (term i)) :
    let τ := finiteVolumeBBFFlavorTwist p θ
    let B i j := finiteVolumeBBFGridBlack Γ τ (site i) (grid j)
    let W i j := finiteVolumeBBFGridWhite Γ τ (site i) (grid j)
    let M := firstStepGaussianLinearGeneratorMap B W
    let C := Matrix.diagonal (fun j => g (grid j).1 (finiteVolumeBBFGridMomentum Γ τ (grid j)))
    let ξ := fun l => site.symm (finiteVolumeBBFSiteLeg Γ l)
    let isBlack := fun (l : JetLeg × Q[Γ]) => decide (l.1.1.val % 2 = 0)
    let v := fun l => if isBlack l then blackVector (ξ l) else whiteVector (ξ l)
    let V := finiteVolumeJetRowPolynomial Γ p (M := Fin 4 × AddChar Q[Γ] ℂ) Prod.fst
      (fun a => finiteVolumeBBFGridMomentum Γ τ (infraredLabelFlavor a.1, a.2))
      (fun a => finiteVolumeBBFGridField Γ grid a.1 a.2) weight K
    (∑ i, term i) + vacuum • (1 : Algebra e) =
      finiteVolumeBBFOrderPolynomial
        (Matrix.of fun i j => finiteVolumeBBFGridPairing Γ τ g (site i) (site j))
        (finiteVolumeBBFSiteWord (d := d)) (finiteVolumeBBFSiteWordCoefficient Γ τ K weight)
        isBlack ξ ξ ((P.comp M) ∘ v) r →
    readChart (finiteVolumeBBFCanonicalChart Γ T) + read (vacuum • (1 : Algebra e) - loc) =
      read (firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod P)).toLinearMap) V) (r + 1) - loc) := by
  intro τ B W M C ξ isBlack v V hindex
  rw [finiteVolumeBBFCanonicalChart_readout_of_selections Γ T readChart read term vacuum loc hterm,
    hindex]
  rw [finiteVolumeBBFOrderPolynomial_eq_chartLogCoefficient Γ p θ hθ g grid site P weight K hK r]

end TiltedIsing.Impl.RG
