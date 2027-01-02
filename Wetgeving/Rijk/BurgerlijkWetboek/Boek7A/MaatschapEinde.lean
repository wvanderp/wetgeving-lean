import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding

/-!
# Burgerlijk Wetboek Boek 7A, titel 9, afdeling 4: het einde van de maatschap (art. 7A:1683–1688)

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wat er met een maatschap kan gebeuren dat art. 7A:1683 noemt. -/
@[artikel "7A:1683"]
inductive Maatschapsgebeurtenis where
  /-- 1°: de tijd waarvoor zij is aangegaan, is om. -/
  | tijdVerlopen
  /-- 2°: het goed dat haar onderwerp is, gaat teniet, of de handeling is volbracht. -/
  | onderwerpWeg
  /-- 3°: een vennoot zegt op aan de andere. -/
  | opzegging
  /-- 4°. -/
  | doodVanVennoot
  | curateleVanVennoot
  | faillissementVanVennoot
  | schuldsaneringVanVennoot
  deriving DecidableEq, Repr

/-- Art. 7A:1683 4°: gaat het om een vennoot persoonlijk? -/
@[artikel "7A:1683"]
def Maatschapsgebeurtenis.persoonVennoot : Maatschapsgebeurtenis → Bool
  | .doodVanVennoot | .curateleVanVennoot | .faillissementVanVennoot | .schuldsaneringVanVennoot => true
  | .tijdVerlopen | .onderwerpWeg | .opzegging => false

/-- Art. 7A:1686: een opzegging is vernietigbaar als zij in strijd met de redelijkheid en billijkheid is (lid 1); een maatschap voor bepaalde tijd of een bepaald werk kan niet worden
opgezegd, tenzij dit is bedongen (lid 2). -/
@[artikel "7A:1686" 1, artikel "7A:1686" 2]
def art7A_1686_opzegging (bepaaldeTijdOfWerk bedongen strijdMetRedelijkheid : Bool) : Option Geldigheid :=
  if bepaaldeTijdOfWerk && !bedongen then none else some (if strijdMetRedelijkheid then .vernietigbaar else .geldig)

/-- Art. 7A:1686 lid 1 met art. 3:52 lid 1 onder d: tot wanneer een onredelijke opzegging kan worden vernietigd: drie jaar nadat die bevoegdheid ten dienste kwam. -/
@[artikel "7A:1686" 1]
def art7A_1686_vernietigbaarTot (tenDienste : Option Dag) : Option Dag := (Vernietigingsgrond.andere tenDienste).laatsteDag

/-- **Een onredelijke opzegging werkt tot zij wordt vernietigd, en daarvoor is drie jaar.** Voor bepaalde tijd kan zonder beding helemaal niet worden opgezegd. -/
theorem art7A_1686_driejaar (d : Dag) (r : Bool) : art7A_1686_opzegging false false true = some .vernietigbaar ∧ art7A_1686_opzegging true false r = none ∧
    art7A_1686_opzegging true true false = some .geldig ∧ art7A_1686_vernietigbaarTot (some d) = some (termijnEinde d 3) ∧ art7A_1686_vernietigbaarTot none = none := by
  refine ⟨rfl, ?_, rfl, rfl, rfl⟩
  cases r <;> rfl

/-- Art. 7A:1683 met 1686 en 1688: ontbindt de gebeurtenis de maatschap? Een opzegging alleen als zij mag (art. 7A:1686); dood niet als is bedongen dat de maatschap voortduurt. -/
@[artikel "7A:1683", artikel "7A:1686" 2, artikel "7A:1688" 1]
def art7A_1683_ontbonden (g : Maatschapsgebeurtenis) (bepaaldeTijdOfWerk opzegBedongen voortzettingBedongen : Bool) : Bool := match g with
  | .opzegging => (art7A_1686_opzegging bepaaldeTijdOfWerk opzegBedongen false).isSome
  | .doodVanVennoot => !voortzettingBedongen
  | _ => true

/-- **Een overlijdensbeding redt de maatschap bij een dood, niet bij een faillissement.** -/
theorem art7A_1688_voortzetting (a b : Bool) : art7A_1683_ontbonden .doodVanVennoot a b true = false ∧ art7A_1683_ontbonden .faillissementVanVennoot a b true = true ∧
    art7A_1683_ontbonden .curateleVanVennoot a b true = true ∧ art7A_1683_ontbonden .opzegging true false true = false ∧ art7A_1683_ontbonden .opzegging false false true = true := by
  cases a <;> cases b <;> decide

/-- Met wie de maatschap na een dood voortduurt. -/
@[artikel "7A:1688" 1]
inductive Voortzetting where
  | metErfgenaam
  | tussenOverblijvenden
  deriving DecidableEq, Repr

/-- Art. 7A:1688 lid 2: wat de erfgenaam krijgt. Alleen bij voortzetting tussen de overblijvenden: de verdeling naar de stand op de dag van overlijden (`standBijOverlijden`), met wat daarna
noodzakelijk volgt uit verrichtingen van vóór die dag. Latere zaken gaan hem niet aan. -/
@[artikel "7A:1688" 2]
def art7A_1688_erfgenaamKrijgt (v : Voortzetting) (standBijOverlijden gevolgenVanEerder latereZaken : Int) : Option Int := match v with
  | .tussenOverblijvenden => some (standBijOverlijden + gevolgenVanEerder)
  | .metErfgenaam => let _ := latereZaken; none

/-- **Wat de overblijvenden na het overlijden verdienen of verliezen, gaat de erfgenaam niet aan**; het staartje van oudere zaken wel. -/
theorem art7A_1688_erfgenaam (s e x y : Int) : art7A_1688_erfgenaamKrijgt .tussenOverblijvenden s e x = art7A_1688_erfgenaamKrijgt .tussenOverblijvenden s e y ∧
    art7A_1688_erfgenaamKrijgt .tussenOverblijvenden 100 (-30) 500 = some 70 ∧ art7A_1688_erfgenaamKrijgt .metErfgenaam s e x = none := ⟨rfl, rfl, rfl⟩

/-- Art. 7A:1684 lid 1 en 3: kan de maatschap zo worden ontbonden? De rechter, op vordering van een vennoot, om gewichtige redenen. De buitengerechtelijke ontbinding van art. 6:265 bestaat niet. -/
@[artikel "7A:1684" 1, artikel "7A:1684" 3]
def art7A_1684_ontbinding (doorRechter gewichtigeRedenen : Bool) : Bool := doorRechter && gewichtigeRedenen

/-- **Een tekortkoming waarmee een gewone overeenkomst met een brief is te ontbinden, ontbindt een maatschap niet**: art. 6:265 geldt niet (lid 3). -/
theorem art7A_1684_geenBrief (t : Tekortkoming) (d : Dag) (_h : t.magOntbinden d true = true) : art7A_1684_ontbinding false true = false := rfl

/-- Art. 7A:1684 lid 2: wie tekortschoot, kan worden veroordeeld tot de schade van art. 6:277. De ontbinding werkt niet terug. -/
@[artikel "7A:1684" 2]
def art7A_1684_vergoeding (tekortgeschoten toegerekend : Bool) (waardeBijNakoming waardeNaOntbinding voordeel : Nat) : Nat :=
  if tekortgeschoten then art6_277_vergoeding toegerekend waardeBijNakoming waardeNaOntbinding voordeel else 0

/-- **Wie niet tekortschoot, betaalt niets.** -/
theorem art7A_1684_alleenTekort (t : Bool) (a b c : Nat) : art7A_1684_vergoeding false t a b c = 0 := rfl

end Wetgeving.BurgerlijkWetboek
