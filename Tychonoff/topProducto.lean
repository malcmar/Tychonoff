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
  := {S | ∃ (Aᵢ : Set (X i)), (espᵢ i).IsOpen Aᵢ ∧ S = preimagen (proyᵢ X i) Aᵢ}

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
def et_producto [∀ (i : I), TopologicalSpace (X i)] [I_nv : Nonempty I]
  : TopologicalSpace ((i : I) → X i) :=
    et_generado_subbase (subbase_esp_prod X) (es_subbase_esp_prod X)

theorem proyecciones_sobreyectivas : ∀ (i : I), sobreyectiva (proyᵢ X i) := by
  intro i₀
  unfold sobreyectiva
  intro xᵢ₀
  -- Aquí necesitamos el axioma de elección!
  -- Porque necesitamos saber que el producto cartesiano tiene algún elemento.
  sorry



-- Observar qué pasa si quitas [I_nv : Nonempty I]
-- Hay alguna forma mejor que usar el @ en continua? Cómo hago para que Lean infiera
-- el typeclass TopologicalSpace de (j : I) → X j sin tener que explicitarlo?
-- Poner instance en vez de def en espacio_producto?
theorem proyecciones_continuas [I_nv : Nonempty I] [espᵢ : ∀ (i : I), TopologicalSpace (X i)] :
  ∀ (i : I), @continua ((j : I) → X j) (X i) (et_producto X) (espᵢ i) (proyᵢ X i) := by
  intro i₀
  unfold continua
  intro Aᵢ₀ abierto_Aᵢ₀
  have preimAᵢ₀_elem_subbase : (preimagen (proyᵢ X i₀) Aᵢ₀) ∈ (subbase_esp_prod X) := by
    unfold subbase_esp_prod
    rw [Set.mem_iUnion]
    use i₀
    unfold subbase_esp_prodᵢ
    rw [Set.mem_ofPred]
    use Aᵢ₀
    -- El use ya nos resuelve la conjunción automáticamente.
  -- Hay que demostrar que todo elemento de la subbase es abierto en la topología generada.
  -- Eso lo hemos hecho en elem_subbase_abierto en el archivo BasesYSubbases.lean
  --Aquí puedo hacer algún unfold para saber mejor qué hay que demostrar?
  exact elem_subbase_abierto (subbase_esp_prod X) (es_subbase_esp_prod X) (preimagen (proyᵢ X i₀) Aᵢ₀) preimAᵢ₀_elem_subbase
  -- Este último exact funciona pero es bastante enrevesado y un poco difícil de leer.
  --Además, se repite demostración de es_subbase_esp_prod X que ya "se sabía"? Parece ineficiente.

#print Nonempty

#check IsOpen
#check TopologicalSpace.IsOpen
#check (proyecciones_sobreyectivas)
