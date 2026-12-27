import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Samenstelling

/-!
# Comptabiliteitswet 2016: wie waarvoor verantwoordelijk is (art. 4.1, 4.2, 4.5, 4.17–4.19)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Taken van een minister (art. 4.1). -/
@[artikel "4.1" 1, artikel "4.1" 2]
inductive Ministertaak where
  /-- Lid 1 onder a, b en c. -/
  | beleid | toezichtUitvoering | beleidOnderzoeken
  /-- Lid 1 onder d en e. -/
  | begrotingsinformatie | jaarverslaginformatie
  /-- Lid 2 onder a en b. -/
  | bedrijfsvoering | bedrijfsvoeringOnderzoeken
  /-- Lid 2 onder c en d. -/
  | begrotingsbeheer | financieelBeheer
  /-- Lid 2 onder e: roerende zaken; `overtollig` (art. 4.19). -/
  | materieelbeheer (overtollig : Bool)
  deriving DecidableEq, Repr

/-- Art. 4.1: hoort de taak alleen bij een minister die een ministerie leidt? -/
@[artikel "4.1" 1, artikel "4.1" 2]
def Ministertaak.alleenMetMinisterie : Ministertaak → Bool
  | .bedrijfsvoering | .bedrijfsvoeringOnderzoeken | .begrotingsbeheer | .financieelBeheer | .materieelbeheer _ => true
  | _ => false

/-- Wie de taak heeft: de minister zelf, de minister die het ministerie leidt, of Financiën. -/
@[artikel "4.1" 1, artikel "4.1" 2, artikel "4.19" 1]
inductive Verantwoordelijke where
  | zelf | leiderMinisterie | financien
  deriving DecidableEq, Repr

/-- Art. 4.1 en 4.19 lid 1: wie is verantwoordelijk, gezien vanuit een minister die wel of geen ministerie leidt? -/
@[artikel "4.1" 1, artikel "4.1" 2, artikel "4.19" 1]
def Ministertaak.verantwoordelijke (leidtMinisterie : Bool) : Ministertaak → Verantwoordelijke
  | .materieelbeheer true => .financien
  | t => if t.alleenMetMinisterie && !leidtMinisterie then .leiderMinisterie else .zelf

/-- **Een minister zonder ministerie gaat over zijn beleid, maar niet over de mensen en het geld waarmee het wordt uitgevoerd.** Overtollige spullen beheert Financiën voor iedereen. -/
theorem minister_zonderMinisterie (t : Ministertaak) : (t.verantwoordelijke false = .zelf ↔ t.alleenMetMinisterie = false) ∧ (t.verantwoordelijke true = .zelf ↔ t ≠ .materieelbeheer true) ∧ Ministertaak.beleid.verantwoordelijke false = .zelf ∧ Ministertaak.financieelBeheer.verantwoordelijke false = .leiderMinisterie := by
  cases t with
  | materieelbeheer o => cases o <;> decide
  | _ => decide

/-! ## Verantwoording bij gedeelde verantwoordelijkheid (art. 4.2) -/

/-- Een organisatie buiten het Rijk krijgt geld uit een of meer begrotingen (art. 4.2). -/
@[artikel "4.2" 1, artikel "4.2" 2, artikel "4.2" 3]
structure Rijksbijdrage where
  /-- De begrotingen waaruit zij komt. De eerste is die van de minister die als eerste verantwoordelijk is. -/
  uitBegrotingen : List Nat
  /-- Een wet verplicht de ontvanger tot een jaarlijkse verantwoording. -/
  jaarlijkseVerantwoordingVerplicht : Bool
  deriving DecidableEq, Repr

/-- Art. 4.2 lid 1 en 2: in welk jaarverslag de informatie komt. Bij meer begrotingen in dat van de eerstverantwoordelijke. -/
@[artikel "4.2" 1, artikel "4.2" 2]
def Rijksbijdrage.inJaarverslagVan (b : Rijksbijdrage) : Option Nat := b.uitBegrotingen.head?

/-- Wat het jaarverslag over de bijdrage moet zeggen (art. 4.2 lid 1 en 3). -/
@[artikel "4.2" 1, artikel "4.2" 3]
inductive Verantwoordingsomvang where
  /-- Alles wat voor de verantwoording nodig is. -/
  | volledig
  /-- Alleen wat de ontvanger volgens zijn eigen voorschrift al aanlevert. -/
  | watErIs
  deriving DecidableEq, Repr

/-- Art. 4.2 lid 3. Interpretatiekeuze: "de ontvanger van de financiële bijdrage, bedoeld in het tweede lid" is alleen de ontvanger uit meer dan één begroting. -/
@[artikel "4.2" 1, artikel "4.2" 3]
def Rijksbijdrage.omvang (b : Rijksbijdrage) : Verantwoordingsomvang := if decide (2 ≤ b.uitBegrotingen.length) && !b.jaarlijkseVerantwoordingVerplicht then .watErIs else .volledig

/-- **Wie van twee ministers geld krijgt, hoeft soms minder te laten zien dan wie van één minister geld krijgt.** De verlichting van lid 3 geldt alleen bij geld uit verschillende begrotingen. -/
theorem bijdrage_tweeMinisters (m n : Nat) (v : Bool) : (Rijksbijdrage.mk [m] v).omvang = .volledig ∧ (Rijksbijdrage.mk [m, n] false).omvang = .watErIs ∧ (Rijksbijdrage.mk [m, n] true).omvang = .volledig ∧ (Rijksbijdrage.mk [m, n] v).inJaarverslagVan = some m := by simp [Rijksbijdrage.omvang, Rijksbijdrage.inJaarverslagVan]

/-! ## De begroting van de Staten-Generaal (art. 4.5) -/

/-- De raming van een Kamer en wat de minister van Binnenlandse Zaken ermee doet, in euro (art. 4.5). -/
@[artikel "4.5" 1, artikel "4.5" 2, artikel "4.5" 3]
structure Kamerraming where
  raming : Nat
  wensMinister : Nat
  /-- Lid 2: een evident zwaarwegende reden (oordeel). -/
  evidentZwaarwegend : Bool
  deriving DecidableEq, Repr

/-- Art. 4.5 lid 2: het bedrag in het begrotingsvoorstel. -/
@[artikel "4.5" 2]
def Kamerraming.inVoorstel (k : Kamerraming) : Nat := if k.evidentZwaarwegend then k.wensMinister else k.raming

/-- Art. 4.5 lid 1 en 3: heeft de minister zich aan zijn plichten gehouden? Overleg is er elk jaar; een motivering is nodig als hij de raming niet geheel overneemt. -/
@[artikel "4.5" 1, artikel "4.5" 3]
def Kamerraming.zorgvuldig (k : Kamerraming) (overlegBeideKamers gemotiveerd : Bool) : Bool := overlegBeideKamers && (k.inVoorstel == k.raming || gemotiveerd)

/-- **De Kamer begroot zichzelf.** Zonder evident zwaarwegende reden neemt de minister haar bedrag over, en wie afwijkt, moet zeggen waarom. -/
theorem kamer_begrootZelf (r w : Nat) (g : Bool) (h : r ≠ w) : (Kamerraming.mk r w false).inVoorstel = r ∧ (Kamerraming.mk r w true).inVoorstel = w ∧ (Kamerraming.mk r w true).zorgvuldig true g = g ∧ (Kamerraming.mk r w false).zorgvuldig true g = true ∧ (Kamerraming.mk r w false).zorgvuldig false g = false := by
  have h' : ¬ w = r := fun e => h e.symm
  simp [Kamerraming.inVoorstel, Kamerraming.zorgvuldig, h']

/-! ## Schatkist, schuld en overtollige zaken (art. 4.17–4.19) -/

/-- Wat er met geld en goed van het Rijk moet gebeuren. -/
@[artikel "4.17" 2, artikel "4.17" 4, artikel "4.18", artikel "4.19" 1, artikel "4.19" 2, artikel "4.19" 3]
inductive Beheertaak where
  /-- Art. 4.17 lid 2: de centrale kassen, en de coördinatie van de departementale kassen. -/
  | centraleKassen | coordinatieDepartementaleKassen
  /-- Een departementale kas zelf beheren. -/
  | departementaleKas
  /-- Art. 4.17 lid 4. -/
  | centraleAdministratie
  /-- Art. 4.18 onder a en b. -/
  | staatsschuld | leningAangaan
  /-- Art. 4.19 lid 2. -/
  | overtolligeZakenAfstoten
  /-- Art. 4.19 lid 3: leningen en garanties aan derden; `bijWet`: bij of krachtens de wet bepaald. -/
  | leningOfGarantie (bijWet : Bool)
  deriving DecidableEq, Repr

/-- Wie het doet. -/
@[artikel "4.17" 2, artikel "4.17" 4, artikel "4.18", artikel "4.19" 1, artikel "4.19" 2, artikel "4.19" 3]
inductive Beheerder where
  | financien | vakminister | samen
  deriving DecidableEq, Repr

/-- Art. 4.17–4.19: wie de taak heeft. -/
@[artikel "4.17" 2, artikel "4.17" 4, artikel "4.18", artikel "4.19" 1, artikel "4.19" 2, artikel "4.19" 3]
def Beheertaak.door : Beheertaak → Beheerder
  | .departementaleKas | .leningOfGarantie true => .vakminister
  | .leningOfGarantie false => .samen
  | _ => .financien

/-- Art. 4.17 lid 1: waar geld dat de Staat heeft, van hemzelf of toevertrouwd, moet staan. -/
@[artikel "4.17" 1]
def inSchatkist (vanRijk toevertrouwd : Bool) : Bool := vanRijk || toevertrouwd

/-- Art. 4.17 lid 3: algemene aanwijzingen van Financiën aan ambtenaren van een ander ministerie. -/
@[artikel "4.17" 3]
def aanwijzingMogelijk (beheertDepartementaleKas algemeen : Bool) : Bool := beheertDepartementaleKas && algemeen

/-- **Financiën beheert de schuld alleen, een garantie samen, en de kas van een ander ministerie niet**, maar het kan de kasbeheerder daar wel algemene aanwijzingen geven, geen opdracht in een enkel geval. Ook geld dat niet van de Staat is, staat in de schatkist. -/
theorem financien_beheer (t : Beheertaak) (k a : Bool) : (t.door = .vakminister ↔ t = .departementaleKas ∨ t = .leningOfGarantie true) ∧ (t.door = .samen ↔ t = .leningOfGarantie false) ∧ (aanwijzingMogelijk k a = true ↔ k = true ∧ a = true) ∧ inSchatkist false true = true ∧ inSchatkist true false = true ∧ inSchatkist false false = false := by
  refine ⟨?_, ?_, by cases k <;> cases a <;> decide, rfl, rfl, rfl⟩ <;> (cases t with
  | leningOfGarantie b => cases b <;> decide
  | _ => decide)

end Wetgeving.Comptabiliteitswet2016
