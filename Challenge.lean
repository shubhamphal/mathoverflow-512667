module

public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral

@[expose] public section
set_option maxSynthPendingDepth 3

namespace Mathoverflow512667

/-- Uniformizer of a finite extension `K / ℚ_[p]`: an irreducible element of `𝒪_K`. -/
def IsUniformizer (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (ϖ : K) : Prop :=
  ∃ x : integralClosure (PadicInt.subring p) K, (x : K) = ϖ ∧ Irreducible x

/-- The cardinality `|μ_{p^∞}(K)|` of the `p`-power roots of unity in `K`. -/
noncomputable def pPowerRootsCard (p : ℕ) (K : Type*) [Field K] : ℕ :=
  Nat.card {ζ : K | ∃ n : ℕ, ζ ^ (p ^ n) = 1}

/-- The maximal Galois pro-`p` extension `K(p)` of `K` inside `AlgebraicClosure K`. -/
noncomputable def maxProPExt (p : ℕ) (K : Type*) [Field K] :
    IntermediateField K (AlgebraicClosure K) :=
  sSup {L : IntermediateField K (AlgebraicClosure K) |
    FiniteDimensional K L ∧ Normal K L ∧ IsPGroup p (L ≃ₐ[K] L)}

/-- The Kummer-cyclotomic subextension `K(ζ_{p^∞}, ϖ^{1/p^∞})` inside `AlgebraicClosure K`. -/
noncomputable def kummerExt (p : ℕ) (K : Type*) [Field K] (ϖ : K) :
    IntermediateField K (AlgebraicClosure K) :=
  IntermediateField.adjoin K {α : AlgebraicClosure K |
    ∃ n : ℕ, α ^ (p ^ n) = 1 ∨ α ^ (p ^ n) = algebraMap K (AlgebraicClosure K) ϖ}

/-- The closed normal kernel `Gal(K(p) / K(ζ_{p^∞}, ϖ^{1/p^∞}))` inside `Gal(K(p)/K)`. -/
noncomputable def kummerKer (p : ℕ) (K : Type*) [Field K] (ϖ : K) :
    Set (maxProPExt p K ≃ₐ[K] maxProPExt p K) :=
  {σ | ∀ α : maxProPExt p K, (α : AlgebraicClosure K) ∈ kummerExt p K ϖ → σ α = α}

/-- The group commutator `[a, b] = a⁻¹ * b⁻¹ * a * b`. -/
def groupComm {H : Type*} [Group H] (a b : H) : H :=
  a⁻¹ * b⁻¹ * a * b

/-- The ordered commutator product `[x 0, x 1] * ⋯ * [x (2m - 2), x (2m - 1)]`. -/
def commPairProd {H : Type*} [Group H] : ℕ → (ℕ → H) → H
  | 0, _ => 1
  | m + 1, x => commPairProd m x * groupComm (x (2 * m)) (x (2 * m + 1))

/-- The Demushkin relator `x₀^q [x₀, x₁] ⋯ [x_d, x_{d+1}]` on `d + 2` generators. -/
def demushkinRelator {H : Type*} [Group H] (q d : ℕ) (x : Fin (d + 2) → H) : H :=
  (x 0) ^ q * commPairProd (d / 2 + 1) (fun i => if h : i < d + 2 then x ⟨i, h⟩ else 1)

/-- The subgroup `(Kˣ)^p` of `p`-th powers in `Kˣ`. -/
def kthPowerSubgroup (p : ℕ) (K : Type*) [Field K] : Subgroup Kˣ :=
  (powMonoidHom p : Kˣ →* Kˣ).range

/-- Whether `N ⊆ G` is the closure of the normal closure of at most `r` elements. -/
def IsClosedNormalGenByLe (G : Type*) [Group G] [TopologicalSpace G] (N : Set G) (r : ℕ) : Prop :=
  ∃ y : Fin r → G, closure ((Subgroup.normalClosure (Set.range y) : Subgroup G) : Set G) = N

/-- Whether `N ⊆ G` is the closure of a finitely generated subgroup of `G`. -/
def IsTopologicallyFGSet (G : Type*) [Group G] [TopologicalSpace G] (N : Set G) : Prop :=
  ∃ (r : ℕ) (y : Fin r → G), closure ((Subgroup.closure (Set.range y) : Subgroup G) : Set G) = N

/-- Existence of an equivariant Demushkin generating tuple of `G_K(p)` matching `kummerKer`. -/
def HasEquivariantDemushkinBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
    (ϖ : K) : Prop :=
  let d := Module.finrank ℚ_[p] K
  let q := pPowerRootsCard p K
  let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
  ∃ x : Fin (d + 2) → G, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
    demushkinRelator q d x = 1 ∧
    ((Subgroup.normalClosure
      (Set.range (fun i : Fin d => x i.succ.succ))).topologicalClosure : Set G) =
        kummerKer p K ϖ

section LocalFieldDVR

variable (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K]

open Polynomial Finset Subgroup Multiplicative IntermediateField Ideal.Quotient Module Ideal

/-- Local Kummer rank: `|Kˣ / (Kˣ)^p| = p ^ ([K : ℚ_[p]] + 2)` for odd `p` and `q > 1`. -/
theorem local_kummer_rank_eq (hodd : Odd p) (hq : 1 < pPowerRootsCard p K) :
    Nat.card (Kˣ ⧸ kthPowerSubgroup p K) = p ^ (Module.finrank ℚ_[p] K + 2) := by
  sorry
end LocalFieldDVR

section HeisenbergKummer

open Polynomial IntermediateField Finset Subgroup Module

/-- The finite Heisenberg group `Heis_3(𝔽_p)` on `(ZMod p)^3`. -/
def HeisenbergFp (p : ℕ) : Type :=
  ZMod p × ZMod p × ZMod p

instance instGroupHeisenbergFp (p : ℕ) : Group (HeisenbergFp p) where
  one := (0, 0, 0); inv x := (-x.1, -x.2.1, -x.2.2 + x.1 * x.2.1)
  mul x y := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2 + x.1 * y.2.1)
  mul_assoc x y z := Prod.ext (add_assoc x.1 y.1 z.1) <| Prod.ext (add_assoc x.2.1 y.2.1 z.2.1) <|
    show x.2.2 + y.2.2 + x.1 * y.2.1 + z.2.2 + (x.1 + y.1) * z.2.1 =
      x.2.2 + (y.2.2 + z.2.2 + y.1 * z.2.1) + x.1 * (y.2.1 + z.2.1) from (congrArg₂ (· + ·)
        (add_right_comm (x.2.2 + y.2.2) (x.1 * y.2.1) z.2.2) ((add_mul x.1 y.1 z.2.1).trans
          (add_comm _ _))).trans <| (add_add_add_comm _ _ _ _).trans <| congrArg₂ (· + ·)
            ((congrArg (· + _) (add_assoc x.2.2 ..)).trans (add_assoc x.2.2 ..)) (mul_add ..).symm
  one_mul x := Prod.ext (zero_add x.1) <| Prod.ext (zero_add x.2.1) <|
    (congrArg (_ + ·) (zero_mul x.2.1)).trans ((add_zero _).trans (zero_add x.2.2))
  mul_one x := Prod.ext (add_zero x.1) <| Prod.ext (add_zero x.2.1) <|
    (congrArg (_ + ·) (mul_zero x.1)).trans ((add_zero _).trans (add_zero x.2.2))
  inv_mul_cancel x := Prod.ext (neg_add_cancel x.1) <| Prod.ext (neg_add_cancel x.2.1) <| (congrArg₂
    (· + ·) (neg_add_cancel_comm x.2.2 _) (neg_mul x.1 x.2.1)).trans (add_neg_cancel _)

/-- The central subgroup `{(0, 0, c)}` of `HeisenbergFp p`. -/
def heisenbergCenter (p : ℕ) : Subgroup (HeisenbergFp p) where
  carrier := {x | x.1 = 0 ∧ x.2.1 = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' ha hb := ⟨(congrArg₂ (· + ·) ha.1 hb.1).trans (add_zero (0 : ZMod p)),
    (congrArg₂ (· + ·) ha.2 hb.2).trans (add_zero (0 : ZMod p))⟩
  inv_mem' ha := ⟨(congrArg Neg.neg ha.1).trans (neg_zero : -(0 : ZMod p) = 0),
    (congrArg Neg.neg ha.2).trans (neg_zero : -(0 : ZMod p) = 0)⟩

/-- `K(u, w)` embeds centrally in a `HeisenbergFp p` Galois extension iff `b` is a `K(u)ˣ`-norm. -/
theorem heisenberg_kummer_iff_isNorm (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ p) {a b : K}
    (ha : ∀ y : K, y ^ p ≠ a)
    (hba : ∀ (r : ℕ) (y : K), y ^ p ≠ a ^ r * b)
    {u w : AlgebraicClosure K} (hu : u ^ p = algebraMap K (AlgebraicClosure K) a)
    (hw : w ^ p = algebraMap K (AlgebraicClosure K) b) :
    (let L12 := IntermediateField.adjoin K ({u, w} : Set (AlgebraicClosure K))
     ∃ E : IntermediateField K (AlgebraicClosure K), L12 ≤ E ∧ FiniteDimensional K E ∧ Normal K E ∧
       ∃ ψ : (E ≃ₐ[K] E) ≃* HeisenbergFp p, ∀ τ : (E ≃ₐ[K] E),
           (∀ x : E, (x : AlgebraicClosure K) ∈ L12 → τ x = x) ↔ ψ τ ∈ heisenbergCenter p) ↔
    (∃ α : IntermediateField.adjoin K ({u} : Set (AlgebraicClosure K)),
      α ≠ 0 ∧ Algebra.norm K α = b) := by
  sorry
end HeisenbergKummer

section CyclotomicUnitNorms

open Polynomial Finset

/-- For odd prime `p`, `m ≥ 1`, and `K = ℚ_[p](ζ_{p^m})`, `N_{K/ℚ_[p]}(𝒪_Kˣ) = 1 + p^m ℤ_[p]`. -/
theorem cyclotomic_padic_unit_norm_eq (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {m : ℕ} (hm : 1 ≤ m) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ m)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤) :
    Set.range (fun u : (integralClosure (PadicInt.subring p) K)ˣ => Algebra.norm ℚ_[p] (u : K)) =
      {y : ℚ_[p] | ∃ z : ℤ_[p], y = 1 + (p : ℚ_[p]) ^ m * (z : ℚ_[p])} := by
  sorry

/-- Uniformizer norm dichotomy for `L = K(ζ_{p^{s+1}})` over `K = ℚ_[p](ζ_{p^s})` (`Odd p`). -/
theorem cyclotomic_uniformizer_norm_dichotomy (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      ((∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖ) ↔
        ∃ z : ℤ_[p],
          Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧
      ((∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖc) ↔ c = 0)) := by
  sorry
end CyclotomicUnitNorms

section ArithmeticObstruction

open QuotientGroup
open Subtype (ext)
open Nat (card)
open Fin (snoc init)
open Set (range)
open Subgroup (closure center mem_center_iff subset_closure closure_le)
open Module (finrank finite_of_finrank_pos finrank_mul_finrank)
open Multiplicative hiding ext
open Polynomial hiding ext
open IntermediateField hiding ext
open PadicInt hiding ext
open AlgEquiv hiding ext
open ZMod hiding card smul_mem
open IsGalois hiding mk normalClosure
open IsAlgClosed hiding mk

/-- The multiplicative group `1 + q ℤ_[p]` as a subtype of `ℤ_[p]`. -/
def OnePlusQ (p q : ℕ) [Fact p.Prime] : Type :=
  {u : ℤ_[p] // (q : ℤ_[p]) ∣ (u - 1)}

lemma onePlusQ_inv_exists {p q : ℕ} [Fact p.Prime] (hdvd : p ∣ q)
    (u : OnePlusQ p q) : ∃ v : ℤ_[p], u.1 * v = 1 ∧ (q : ℤ_[p]) ∣ (v - 1) :=
  u.2.elim fun z hz => have hlt : ‖1 - u.1‖ < 1 := (norm_sub_rev (1 : ℤ_[p]) u.1).trans_lt <|
    (PadicInt.norm_lt_one_iff_dvd _).mpr ((Nat.cast_dvd_cast hdvd).trans ⟨z, hz⟩)
  have hu : IsUnit u.1 := PadicInt.isUnit_iff.mpr <| (PadicInt.norm_le_one u.1).antisymm (not_lt.mp
    fun h => (((norm_one.symm.trans (congrArg (‖·‖) (sub_add_cancel 1 u.1).symm)).trans_le
      (PadicInt.nonarchimedean _ u.1)).trans_lt (max_lt hlt h)).false); let w : ℤ_[p] := ↑hu.unit⁻¹
  ⟨w, hu.mul_val_inv, -(z * w), ((congrArg₂ (· - ·) (one_mul w).symm hu.mul_val_inv.symm).trans
    ((sub_mul 1 u.1 w).symm.trans (congrArg (· * w) ((neg_sub u.1 1).symm.trans (congrArg (-·) hz))
      ))).trans ((neg_mul _ w).trans ((congrArg (-·) (mul_assoc _ z w)).trans (mul_neg ..).symm))⟩

noncomputable instance instCommGroupOnePlusQ (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    CommGroup (OnePlusQ p q) where
  one := ⟨1, (sub_self (1 : ℤ_[p])).symm ▸ dvd_zero _⟩
  mul a b := ⟨a.1 * b.1, let ⟨x, hx⟩ := a.2; let ⟨y, hy⟩ := b.2; ⟨x * b.1 + y, ((sub_add_sub_cancel
    (a.1 * b.1) b.1 1).symm.trans (congrArg₂ (· + ·) ((sub_one_mul a.1 b.1).symm.trans (hx ▸
      mul_assoc _ x b.1)) hy)).trans (mul_add (q : ℤ_[p]) (x * b.1) y).symm⟩⟩
  inv a := ⟨_, (Classical.choose_spec (onePlusQ_inv_exists Fact.out a)).2⟩
  mul_assoc _ _ _ := ext (mul_assoc ..); one_mul _ := ext (one_mul _); mul_one _ := ext (mul_one _)
  mul_comm _ _ := ext (mul_comm ..); inv_mul_cancel a := ext <|
    (mul_comm _ a.1).trans (Classical.choose_spec (onePlusQ_inv_exists Fact.out a)).1
noncomputable instance instMetricSpaceOnePlusQ (p q : ℕ) [Fact p.Prime] :
    MetricSpace (OnePlusQ p q) := Subtype.metricSpace

/-- The compact pro-`p` semidirect product `ℤ_[p] ⋊ (1 + q ℤ_[p])`. -/
def ZpSemidirect (p q : ℕ) [Fact p.Prime] : Type :=
  ℤ_[p] × OnePlusQ p q

noncomputable instance instGroupZpSemidirect (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    Group (ZpSemidirect p q) where
  one := (0, 1)
  mul x y := (x.1 + x.2.1 * y.1, x.2 * y.2)
  inv x := (-(x.2⁻¹).1 * x.1, x.2⁻¹)
  mul_assoc x y z := Prod.ext ((add_assoc x.1 _ _).trans (congrArg (x.1 + ·)
    ((congrArg (_ + ·) (mul_assoc x.2.1 y.2.1 z.1)).trans (mul_add x.2.1 y.1 _).symm)))
    (mul_assoc x.2 y.2 z.2)
  one_mul x := Prod.ext ((zero_add _).trans (one_mul x.1)) (one_mul x.2); mul_one x := Prod.ext
    ((congrArg (x.1 + ·) (mul_zero x.2.1)).trans (add_zero x.1)) (mul_one x.2); inv_mul_cancel x :=
    Prod.ext ((congrArg (· + _) (neg_mul _ x.1)).trans (neg_add_cancel _)) (inv_mul_cancel x.2)

noncomputable instance instMetricSpaceZpSemidirect (p q : ℕ) [Fact p.Prime] :
    MetricSpace (ZpSemidirect p q) := Prod.metricSpaceMax

instance instT2ZpSemidirect (p q : ℕ) [Fact p.Prime] : T2Space (ZpSemidirect p q) := inferInstance

/-- Structure of `Gal(kummerExt p K ϖ / K)` as `ℤ_[p] ⋊ (1 + q ℤ_[p])` for odd `p` and `q > 1`. -/
theorem kummer_galois_structure (p : ℕ) [Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ _ : Fact (p ∣ pPowerRootsCard p K),
      kummerExt p K ϖ ≤ maxProPExt p K ∧ Normal K (kummerExt p K ϖ) ∧
      Nonempty ((kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
        ZpSemidirect p (pPowerRootsCard p K)) := by
  sorry

/-- If `ϖ ∈ N_{K(ζ^{1/p})/K}(K(ζ^{1/p})ˣ)`, `kummerKer p K ϖ` needs `> d` normal generators. -/
theorem norm_uniformizer_heisenberg_obstruction (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ζ : K} (hζ : IsPrimitiveRoot ζ (pPowerRootsCard p K))
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ)
    {ϖ : K} (hϖ : IsUniformizer p K ϖ)
    (hnorm : ∃ α : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
      α ≠ 0 ∧ Algebra.norm K α = ϖ) :
    ¬ IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ)
        (Module.finrank ℚ_[p] K) ∧
    ¬ HasEquivariantDemushkinBasis p K ϖ := by
  sorry

/-- `kummerKer p K ϖ` is never topologically finitely generated for odd `p` and `q > 1`. -/
theorem kummer_kernel_not_topologically_fg (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ¬ IsTopologicallyFGSet (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ) := by
  sorry

/-- Cyclotomic counterexample `K = ℚ_[p](ζ_{p^s})` with uniformizer `ϖ = 1 - ζ_{p^s}` (`p` odd). -/
theorem cyclotomic_padic_counterexample (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ (K : IntermediateField ℚ_[p] (AlgebraicClosure ℚ_[p]))
      (_ : FiniteDimensional ℚ_[p] K) (ϖ : K), Module.finrank ℚ_[p] K = p ^ (s - 1) * (p - 1) ∧
      pPowerRootsCard p K = p ^ s ∧
      1 < pPowerRootsCard p K ∧
      IsUniformizer p K ϖ ∧
      ¬ IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ)
          (Module.finrank ℚ_[p] K) ∧
      ¬ HasEquivariantDemushkinBasis p K ϖ ∧
      ¬ IsTopologicallyFGSet (maxProPExt p K ≃ₐ[K] maxProPExt p K) (kummerKer p K ϖ) := by
  sorry

/-- Disproof of the equivariant Demushkin presentation conjecture for local pro-`p` groups. -/
theorem mathoverflow_512667 :
    ¬ (∀ (p : ℕ) [Fact p.Prime], Odd p →
      ∀ (K : Type) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K],
        let d := Module.finrank ℚ_[p] K
        let q := pPowerRootsCard p K
        1 < q →
        ∀ (ϖ : K), IsUniformizer p K ϖ →
          let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
          ∃ x : Fin (d + 2) → G, (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
            demushkinRelator q d x = 1 ∧
            ((Subgroup.normalClosure
              (Set.range (fun i : Fin d => x i.succ.succ))).topologicalClosure : Set G) =
                kummerKer p K ϖ) := by
  sorry
end ArithmeticObstruction

section QCentralSeries
open scoped commutatorElement
open Subgroup QuotientGroup
open FreeGroup (lift of ext_hom lift_apply_of)

/-- Descending `q`-central series of `H`. -/
def qCentral (q : ℕ) (H : Type*) [Group H] : ℕ → Subgroup H
  | 0 => ⊤
  | k + 1 => Subgroup.closure
      ({g : H | ∃ x ∈ qCentral q H k, g = x ^ q} ∪
       {g : H | ∃ (a : H) (x : H), x ∈ qCentral q H k ∧ g = groupComm a x})

instance qCentral_normal (q : ℕ) (H : Type*) [Group H] (k : ℕ) : (qCentral q H k).Normal :=
  Nat.recOn k (Subgroup.normal_of_characteristic ⊤) fun k hk => ⟨fun _ hn g => (Subgroup.closure_le
    (Subgroup.comap (MulAut.conj g).toMonoidHom (qCentral q H (k + 1)))).mpr (fun _ h => let φ :=
      (MulAut.conj g).toMonoidHom; h.elim (fun h => h.elim fun x => And.elim fun hx (he : _ = _) =>
        he.substr (Subgroup.mem_comap.mpr ((map_pow φ x q).substr (Subgroup.subset_closure (.inl
          ⟨φ x, hk.conj_mem x hx g, rfl⟩))))) fun h => h.elim fun a h => h.elim fun x => And.elim
        fun hx (he : _ = _) => he.substr <| show φ (groupComm a x) ∈ _ from Set.mem_of_eq_of_mem
          ((map_mul φ _ x).trans (congrArg (· * _) ((map_mul φ _ a).trans (congrArg (· * _)
            ((map_mul φ _ _).trans (congrArg₂ (· * ·) (map_inv φ a) (map_inv φ x)))))))
          (Subgroup.subset_closure (.inr ⟨φ a, φ x, hk.conj_mem x hx g, rfl⟩))) hn⟩
lemma qCentral_succ_le (q : ℕ) (H : Type*) [Group H] (k : ℕ) : qCentral q H (k + 1) ≤
    qCentral q H k := Nat.recOn k le_top fun _ ih => (Subgroup.closure_le _).mpr fun _ h =>
  Or.elim h (fun h => Exists.elim h fun _ => And.elim fun hx e => e ▸ Subgroup.subset_closure
    (.inl ⟨_, ih hx, rfl⟩)) fun h => Exists.elim h fun a h => Exists.elim h fun _ =>
      And.elim fun hx e => e ▸ Subgroup.subset_closure (.inr ⟨a, _, ih hx, rfl⟩)
end QCentralSeries

section ProPDemushkinLifting
open Subgroup
open QuotientGroup hiding lift
open Set hiding center
open FreeGroup (lift of ext_hom lift_apply_of)

/-- Depth-`k` `p`-central free quotient. -/
abbrev FreePQuot (p n k : ℕ) : Type :=
  FreeGroup (Fin n) ⧸ qCentral p (FreeGroup (Fin n)) k

/-- Transition homomorphism from depth `k + 1` to depth `k` of `FreePQuot`. -/
def freePQuotStep (p n k : ℕ) : FreePQuot p n (k + 1) →* FreePQuot p n k :=
  have _ := qCentral_normal p (FreeGroup (Fin n)) (k + 1)
  have _ := qCentral_normal p (FreeGroup (Fin n)) k
  QuotientGroup.map _ _ (MonoidHom.id _)
    ((Subgroup.comap_id (qCentral p (FreeGroup (Fin n)) k)).symm ▸
      qCentral_succ_le p (FreeGroup (Fin n)) k)

instance instTopFreePQuot (p n k : ℕ) : TopologicalSpace (FreePQuot p n k) := ⊥
instance instDiscFreePQuot (p n k : ℕ) : DiscreteTopology (FreePQuot p n k) := ⟨rfl⟩

/-- Free pro-`p` group of rank `n`. -/
def FreeProP (p n : ℕ) : Type :=
  {x : ∀ k : ℕ, FreePQuot p n k // ∀ k : ℕ, freePQuotStep p n k (x (k + 1)) = x k}

instance instGroupFreeProP (p n : ℕ) : Group (FreeProP p n) where
  one := ⟨1, fun k => map_one (freePQuotStep p n k)⟩
  mul a b := ⟨a.1 * b.1, fun k => (map_mul _ _ _).trans (congrArg₂ _ (a.2 k) (b.2 k))⟩
  inv a := ⟨a.1⁻¹, fun k => (map_inv _ _).trans (congrArg _ (a.2 k))⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc ..)
  one_mul _ := Subtype.ext (one_mul ..); mul_one _ := Subtype.ext (mul_one ..)
  inv_mul_cancel _ := Subtype.ext (inv_mul_cancel ..)
instance instTopFreeProP (p n : ℕ) : TopologicalSpace (FreeProP p n) :=
  .induced Subtype.val Pi.topologicalSpace
instance instT2FreeProP (p n : ℕ) : T2Space (FreeProP p n) :=
  .of_injective_continuous Subtype.val_injective continuous_induced_dom
instance instTopGroupFreeProP (p n : ℕ) : IsTopologicalGroup (FreeProP p n) :=
  Topology.IsInducing.subtypeVal.topologicalGroup
    (⟨⟨Subtype.val, rfl⟩, fun _ _ => rfl⟩ : FreeProP p n →* ∀ k, FreePQuot p n k)

/-- Canonical homomorphism from the abstract free group into `FreeProP p n`. -/
def freeProPOf (p n : ℕ) : FreeGroup (Fin n) →* FreeProP p n where
  toFun w := ⟨fun _ => QuotientGroup.mk w, fun _ => rfl⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The `i`-th canonical topological generator of `FreeProP p n`. -/
def freeProPGen (p n : ℕ) (i : Fin n) : FreeProP p n :=
  freeProPOf p n (FreeGroup.of i)

/-- The canonical Demushkin relator word of invariant `q` in `2 * g` generators. -/
def demushkinWord (q g : ℕ) : FreeGroup (Fin (2 * g)) :=
  (if h : 0 < 2 * g then (FreeGroup.of ⟨0, h⟩) ^ q else 1) *
    commPairProd g (fun i => if h : i < 2 * g then FreeGroup.of ⟨i, h⟩ else 1)

/-- Closed normal subgroup of `FreeProP p (2 * g)` generated by `demushkinWord q g`. -/
def demushkinRelSub (p q g : ℕ) : Subgroup (FreeProP p (2 * g)) :=
  (Subgroup.normalClosure ({freeProPOf p (2 * g) (demushkinWord q g)} : Set _)).topologicalClosure

instance instNormalDemushkinRelSub (p q g : ℕ) : (demushkinRelSub p q g).Normal :=
  is_normal_topologicalClosure _

/-- Pro-`p` Demushkin group of invariant `q`. -/
def DemushkinGroup (p q g : ℕ) : Type :=
  FreeProP p (2 * g) ⧸ demushkinRelSub p q g

instance instGroupDemushkin (p q g : ℕ) : Group (DemushkinGroup p q g) :=
  QuotientGroup.Quotient.group _
instance instTopDemushkin (p q g : ℕ) : TopologicalSpace (DemushkinGroup p q g) :=
  QuotientGroup.instTopologicalSpace _
instance instTopGroupDemushkin (p q g : ℕ) : IsTopologicalGroup (DemushkinGroup p q g) :=
  QuotientGroup.instIsTopologicalGroup (demushkinRelSub p q g)
instance instT2Demushkin (p q g : ℕ) : T2Space (DemushkinGroup p q g) :=
  have : IsClosed (demushkinRelSub p q g : Set (FreeProP p (2 * g))) :=
    isClosed_topologicalClosure _
  inferInstanceAs (T2Space (FreeProP p (2 * g) ⧸ demushkinRelSub p q g))

/-- Quotient homomorphism from `FreeProP p (2 * g)` onto `DemushkinGroup p q g`. -/
def demushkinMk (p q g : ℕ) : FreeProP p (2 * g) →* DemushkinGroup p q g :=
  QuotientGroup.mk' (demushkinRelSub p q g)

/-- The `i`-th canonical topological generator of `DemushkinGroup p q g`. -/
def demushkinGen (p q g : ℕ) (i : Fin (2 * g)) : DemushkinGroup p q g :=
  demushkinMk p q g (freeProPGen p (2 * g) i)

/-- Canonical dualizing unit `(1 - q)⁻¹` in `OnePlusQ p q`. -/
noncomputable def dualizingUnit (p q : ℕ) [Fact p.Prime] [Fact (p ∣ q)] : OnePlusQ p q :=
  (⟨1 - (q : ℤ_[p]), (sub_sub_cancel_left 1 (q : ℤ_[p])).symm ▸ (dvd_refl _).neg_right⟩ :
    OnePlusQ p q)⁻¹

/-- Canonical dualizing character. -/
noncomputable def dualizingChar (p q g : ℕ) [Fact p.Prime] [Fact (p ∣ q)] :
    DemushkinGroup p q g →* OnePlusQ p q := @dite _ (∃ χ : DemushkinGroup p q g →* OnePlusQ p q,
      Continuous χ ∧ ∀ j, χ (demushkinGen p q g j) = if j.1 = 1 then dualizingUnit p q else 1)
      (Classical.propDecidable _) (fun h => Classical.choose h) (fun _ => 1)

/-- Basis uniqueness and invariance of `dualizingChar`. -/
theorem dualizingChar_unique (p q : ℕ) [hp : Fact p.Prime] [hq : Fact (p ∣ q)]
    {g : ℕ} (hg : 1 ≤ g) :
    (∀ z : Fin (2 * g) → DemushkinGroup p q g,
      (Subgroup.closure (Set.range z)).topologicalClosure = ⊤ →
      demushkinRelator q (2 * g - 2)
        (fun i => z (i.cast (Nat.sub_add_cancel (Nat.mul_le_mul_left 2 hg)))) = 1 →
      ∀ j : Fin (2 * g), dualizingChar p q g (z j) = if j.1 = 1 then dualizingUnit p q else 1) ∧
    (∀ (α : DemushkinGroup p q g ≃ₜ* DemushkinGroup p q g),
      (dualizingChar p q g).comp α.toMulEquiv.toMonoidHom = dualizingChar p q g) := by
  sorry
end ProPDemushkinLifting

section ProPDemushkinMain

open Multiplicative Function
open Pi (single single_apply)
open Finset (sum_congr sum_comm sum_add_distrib sum_neg_distrib sum_mul mul_sum sum_induction)
open Set (range singleton_subset_iff range_subset_iff mem_range_self)
open Subgroup (normalClosure normalClosure_le_normal subset_normalClosure list_prod_mem mem_top
  is_normal_topologicalClosure isClosed_topologicalClosure closure_le subset_closure)
open QuotientGroup (mk mk' eq_one_iff lift_mk mk_surjective mk_mul mk_inv)
open FreeGroup (of lift lift_apply_of ext_hom induction_on)

instance instTopologicalSpaceHeisenbergFp (p : ℕ) : TopologicalSpace (HeisenbergFp p) := ⊥

/-- `HeisenbergFp p` carries the discrete topology. -/
instance instDiscreteTopologyHeisenbergFp (p : ℕ) : DiscreteTopology (HeisenbergFp p) := ⟨rfl⟩

/-- Existence of a continuous surjective `HeisenbergFp p` quotient centralizing `π.ker`. -/
def HasHeisenbergLift (p : ℕ) {G H : Type*} [Group G] [TopologicalSpace G]
    [Group H] (π : G →* H) : Prop :=
  ∃ ψ : G →* HeisenbergFp p,
    Continuous ψ ∧ Function.Surjective ψ ∧ ∀ x ∈ π.ker, ψ x ∈ heisenbergCenter p

/-- Exact normal-generator dichotomy for kernels of genus-`g` to genus-`1` Demushkin surjections. -/
theorem normal_gen_demushkin_kernel_dichotomy (p q : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    [hq : Fact (p ∣ q)] {g : ℕ} (hg : 2 ≤ g)
    (π : DemushkinGroup p q g →* DemushkinGroup p q 1)
    (hπc : Continuous π) (hπs : Function.Surjective π) :
    let d := 2 * g - 2
    IsClosedNormalGenByLe (DemushkinGroup p q g) π.ker (d + 1) ∧
    ¬ IsClosedNormalGenByLe (DemushkinGroup p q g) π.ker (d - 1) ∧
    (IsClosedNormalGenByLe (DemushkinGroup p q g) π.ker d ↔ ¬ HasHeisenbergLift p π) := by
  sorry
end ProPDemushkinMain

section ProPDemushkinMain2

/-- Equivariant Demushkin basis criterion for genus `1`. -/
theorem equivariant_demushkin_basis_iff (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s g : ℕ} (hs : 1 ≤ s) (hg : 2 ≤ g) [hq : Fact (p ∣ p ^ s)]
    (π : DemushkinGroup p (p ^ s) g →* DemushkinGroup p (p ^ s) 1)
    (hπc : Continuous π) (hπs : Function.Surjective π) :
    let q := p ^ s
    (∃ (x : Fin (2 * g) → DemushkinGroup p q g) (y : Fin 2 → DemushkinGroup p q 1),
      (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
      demushkinRelator q (2 * g - 2)
        (fun i => x (i.cast (Nat.sub_add_cancel
          (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))))) = 1 ∧
      (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ ∧
      demushkinRelator q 0 y = 1 ∧
      π (x ⟨0, Nat.mul_pos Nat.zero_lt_two (Nat.zero_lt_of_lt hg)⟩) = y 0 ∧
      π (x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two
        (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))⟩) = y 1 ∧
      ∀ j : Fin (2 * g), 2 ≤ j.1 → π (x j) = 1) ↔
    (¬ HasHeisenbergLift p π ∧
      dualizingChar p (p ^ s) g = (dualizingChar p (p ^ s) 1).comp π) := by
  sorry
end ProPDemushkinMain2

section ProPDemushkinFinal

open Polynomial Subgroup QuotientGroup IntermediateField IsAlgClosed

/-- Depth-`k` dualizing-character obstruction to equivariant Demushkin bases (`g ≥ 2`, `k ≥ 1`). -/
theorem depth_k_dualizing_obstruction (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s g k : ℕ} (hs : 1 ≤ s) (hg : 2 ≤ g) (hk : 1 ≤ k) [Fact (p ∣ p ^ s)] :
    ∃ π : DemushkinGroup p (p ^ s) g →* DemushkinGroup p (p ^ s) 1,
      Continuous π ∧ Function.Surjective π ∧
      ¬ HasHeisenbergLift p π ∧
      IsClosedNormalGenByLe (DemushkinGroup p (p ^ s) g)
        (π.ker : Set (DemushkinGroup p (p ^ s) g)) (2 * g - 2) ∧
      (∀ z : DemushkinGroup p (p ^ s) g, ((p ^ s : ℕ) : ℤ_[p]) ^ k ∣
          ((dualizingChar p (p ^ s) g z).1 - (dualizingChar p (p ^ s) 1 (π z)).1)) ∧
      (∃ z : DemushkinGroup p (p ^ s) g, ¬ ((p : ℤ_[p]) * ((p ^ s : ℕ) : ℤ_[p]) ^ k) ∣
          ((dualizingChar p (p ^ s) g z).1 - (dualizingChar p (p ^ s) 1 (π z)).1)) ∧
      ¬ ∃ (x : Fin (2 * g) → DemushkinGroup p (p ^ s) g)
          (y : Fin 2 → DemushkinGroup p (p ^ s) 1),
          (Subgroup.closure (Set.range x)).topologicalClosure = ⊤ ∧
          demushkinRelator (p ^ s) (2 * g - 2)
            (fun i => x (i.cast (Nat.sub_add_cancel
              (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))))) = 1 ∧
          (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ ∧
          demushkinRelator (p ^ s) 0 y = 1 ∧
          π (x ⟨0, Nat.mul_pos Nat.zero_lt_two (Nat.zero_lt_of_lt hg)⟩) = y 0 ∧
          π (x ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two
            (Nat.mul_le_mul_left 2 (Nat.one_le_of_lt hg))⟩) = y 1 ∧
          ∀ j : Fin (2 * g), 2 ≤ j.1 → π (x j) = 1 := by
  sorry

/-- Rank-`2` Demushkin structure of `Gal(K(ζ_{p^∞}, ϖ^{1/p^∞})/K)` with cyclotomic alignment. -/
theorem kummer_galois_iso_demushkin2 (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hq : 1 < pPowerRootsCard p K) {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    ∃ (_ : Fact (p ∣ pPowerRootsCard p K))
      (ιH : (kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) ≃ₜ*
        DemushkinGroup p (pPowerRootsCard p K) 1),
      ∀ (σ : kummerExt p K ϖ ≃ₐ[K] kummerExt p K ϖ) (m : ℕ) (η : kummerExt p K ϖ), η ^ (p ^ m) = 1 →
          ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣
              ((dualizingChar p (pPowerRootsCard p K) 1 (ιH σ)).1 - (u : ℤ_[p])) ∧
            σ η = η ^ u := by
  sorry

/-- Arithmetic uniformizer characterization of equivariant Demushkin bases of `Gal(K(p)/K)`. -/
theorem arithmetic_demushkin_uniformizer_iff (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (heven : Even (Module.finrank ℚ_[p] K))
    (hq : 1 < pPowerRootsCard p K) [hqf : Fact (p ∣ pPowerRootsCard p K)]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (pPowerRootsCard p K))
    {ξ : AlgebraicClosure K} (hξ : ξ ^ p = algebraMap K (AlgebraicClosure K) ζ)
    (ιG : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1) ≃ₜ*
      (maxProPExt p K ≃ₐ[K] maxProPExt p K))
    (hιG : ∀ (a : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1))
        (m : ℕ) (η : maxProPExt p K), η ^ (p ^ m) = 1 →
          ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣
              ((dualizingChar p (pPowerRootsCard p K)
                (Module.finrank ℚ_[p] K / 2 + 1) a).1 - (u : ℤ_[p])) ∧
            ιG a η = η ^ u)
    {ϖ : K} (hϖ : IsUniformizer p K ϖ) :
    let d := Module.finrank ℚ_[p] K
    let G := (maxProPExt p K ≃ₐ[K] maxProPExt p K)
    IsClosedNormalGenByLe G (kummerKer p K ϖ) (d + 1) ∧
    ¬ IsClosedNormalGenByLe G (kummerKer p K ϖ) (d - 1) ∧
    (HasEquivariantDemushkinBasis p K ϖ ↔ IsClosedNormalGenByLe G (kummerKer p K ϖ) d) ∧
    (HasEquivariantDemushkinBasis p K ϖ ↔
      ¬ ∃ y : IntermediateField.adjoin K ({ξ} : Set (AlgebraicClosure K)),
          y ≠ 0 ∧ Algebra.norm K y = ϖ) := by
  sorry

/-- Cyclotomic `p`-adic uniformizer classification (`K = ℚ_[p](ζ_{p^s})`, `Odd p`, `s ≥ 1`). -/
theorem cyclotomic_demushkin_uniformizer_iff (p : ℕ) [hp : Fact p.Prime] (hodd : Odd p)
    {s : ℕ} (hs : 1 ≤ s) (K : Type*) [Field K] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ (p ^ s)) (hgen : Algebra.adjoin ℚ_[p] ({ζ} : Set K) = ⊤)
    [hqf : Fact (p ∣ pPowerRootsCard p K)]
    (ιG : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1) ≃ₜ*
      (maxProPExt p K ≃ₐ[K] maxProPExt p K))
    (hιG : ∀ (a : DemushkinGroup p (pPowerRootsCard p K) (Module.finrank ℚ_[p] K / 2 + 1))
        (m : ℕ) (η : maxProPExt p K), η ^ (p ^ m) = 1 →
          ∃ u : ℕ, (p : ℤ_[p]) ^ m ∣
              ((dualizingChar p (pPowerRootsCard p K)
                (Module.finrank ℚ_[p] K / 2 + 1) a).1 - (u : ℤ_[p])) ∧
            ιG a η = η ^ u) :
    (∀ ϖ : K, IsUniformizer p K ϖ →
      (HasEquivariantDemushkinBasis p K ϖ ↔
        IsClosedNormalGenByLe (maxProPExt p K ≃ₐ[K] maxProPExt p K)
          (kummerKer p K ϖ) (Module.finrank ℚ_[p] K)) ∧
      (HasEquivariantDemushkinBasis p K ϖ ↔
        ¬ ∃ z : ℤ_[p],
            Algebra.norm ℚ_[p] ϖ = (p : ℚ_[p]) * (1 + (p : ℚ_[p]) ^ (s + 1) * (z : ℚ_[p])))) ∧
    (∀ c : Fin p, let ϖc : K := (1 + (c.1 : K) * (p : K)) * (1 - ζ)
      IsUniformizer p K ϖc ∧ (HasEquivariantDemushkinBasis p K ϖc ↔ c ≠ 0)) := by
  sorry
end ProPDemushkinFinal

end Mathoverflow512667

end
