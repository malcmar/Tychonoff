import Mathlib.Tactic
import Tychonoff.Basic
import Tychonoff.BasesYSubbases

/-! # En este archivo definiremos la topología producto dada una familia de espacios topológicos. -/

-- I será nuestro conjunto de índices y X una función que a cada índice le asigna un conjunto/tipo.
-- Ponemos I entre llaves {} porque se puede inferir dado X.
variable {I : Type*} (X : I → Type*)

-- Definimos la proyección i-ésima. Dado un índice fijo i₀, devuelve una función que para cada
-- elemento del producto cartesiano devuelve su coordenada i₀-ésima.
def proyᵢ (i₀ : I) : ((i : I) → X i) → X i₀ := fun f => f i₀

#check proyᵢ

/-! ## Definimos la colección de subconjuntos del producto cartesiano que desupés
    ## demostraremos que es subbase.
-/

-- Para cada Aᵢ abierto en el espacio X i, el conjunto de los elementos del producto cartesiano
-- cuya coordenada i-ésima está en Aᵢ pertenece a la colección subbase_esp_prodᵢ.
def subbase_esp_prodᵢ [espᵢ : ∀ (i : I), TopologicalSpace (X i)] (i : I) : Set (Set ((i : I) → X i))
  := {S | ∃ (Aᵢ : Set (X i)), IsOpen Aᵢ ∧ S = preimagen (proyᵢ X i) Aᵢ}

def subbase_esp_prod [∀ (i : I), TopologicalSpace (X i)] : Set (Set ((i : I) → X i)) :=
  ⋃ (i : I), subbase_esp_prodᵢ X i
-- Aunque aparece la palabra subbase en la definición, todavía no hemos demostrado que lo sea.

/- ## Demostramos que la colección de subconjuntos del producto cartesiano definida anteriormente
   ## es una subbase.
-/

theorem es_subbase_esp_prod [espᵢ : ∀ (i : I), TopologicalSpace (X i)] [I_nv : Nonempty I]
  : es_subbase (subbase_esp_prod X) := by
    obtain ⟨i₀⟩ := I_nv
    unfold es_subbase
    intro x
    use @Set.univ ((i :I) → X i)
    constructor
    · unfold subbase_esp_prod
      rw [Set.mem_iUnion]
      use i₀
      unfold subbase_esp_prodᵢ
      --rw [Set.mem_ofPred]
      use @Set.univ (X i₀)
      constructor
      · exact (espᵢ i₀).isOpen_univ
      · ext y
        constructor <;> intro hy
        · unfold preimagen ; rw [Set.mem_ofPred]
          unfold proyᵢ
          trivial
        · trivial
    · trivial


/-! ## Definimos la topología producto sobre el producto cartesiano
    ## como la generada por la subbase antes definida.
-/

@[instance_reducible]
def espacio_producto [∀ (i : I), TopologicalSpace (X i)] [I_nv : Nonempty I]
  : TopologicalSpace ((i : I) → X i) :=
    et_generado_subbase (subbase_esp_prod X) (es_subbase_esp_prod X)

#print Nonempty
#check preimagen
