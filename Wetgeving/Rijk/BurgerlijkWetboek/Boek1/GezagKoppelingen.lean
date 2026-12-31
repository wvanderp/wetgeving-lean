import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Levensonderhoud
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naam
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Omgang
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Voogdij
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats

/-!
# Burgerlijk Wetboek Boek 1: gezag met andere titels (art. 1:235 lid 4, 1:253a, 1:253t lid 5, 1:253w en 1:282 lid 5 en 7)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Deze leden rekenen met de regels over woonplaats (titel 3), de naam (titel 2), omgang (titel 15) en levensonderhoud (titel 17). De rest staat in `Minderjarigen.lean` en `OuderlijkGezag.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Handlichting en woonplaats (art. 1:235 lid 4) -/

/-- Art. 1:235 lid 4, tweede zin: art. 1:12 lid 1 "geldt voor die handelingen niet". Voor handelingen waartoe hij krachtens de handlichting bekwaam is, volgt de minderjarige niet de woonplaats van wie het gezag heeft, maar telt de zijne. -/
@[artikel "1:235" 4]
def art1_235_lid4_woonplaats (p : Woonpersoon) (soort : Handelingssoort) (handlichting : List Handelingssoort) : Option Plaats :=
  if soort.onderHandlichting handlichting then ({ p with afhankelijk := .zelfstandig } : Woonpersoon).woonplaats else p.woonplaats

/-- **Een zeventienjarige met een eigen zaak in Zwolle heeft voor die zaak daar zijn woonplaats, ook als zijn moeder in Utrecht woont.** Voor al het andere volgt hij haar. -/
theorem art1_235_lid4_eigenZaak :
    let p : Woonpersoon := { eigen := ⟨some "Zwolle", none⟩, afhankelijk := .eenGezag (some "Utrecht") }
    art1_235_lid4_woonplaats p .beroepOfBedrijf [.beroepOfBedrijf] = some "Zwolle" ∧ art1_235_lid4_woonplaats p .overig [.beroepOfBedrijf] = some "Utrecht" ∧
      art1_235_lid4_woonplaats p .beroepOfBedrijf [] = some "Utrecht" := by decide

/-! ## De regeling tussen ouders (art. 1:253a) -/

/-- Art. 1:253a lid 2: kan de rechtbank dit onderdeel vaststellen? Op verzoek van een ouder, bij gezamenlijk gezag (`g`). Een tijdelijk contactverbod kan "met overeenkomstige toepassing van artikel 377a, derde lid", dus alleen op een van de gronden voor ontzegging van
omgang (`f`). -/
@[artikel "1:253a" 2]
def Gezagsregeling.vaststelbaar (r : Gezagsregeling) (g : Gezagsgeschil) (f : Ontzeggingsfeiten) : Bool :=
  g.gezamenlijkGezag && g.doorOuder && (r != .tijdelijkContactverbod || f.ontzeggen)

/-- **Een ouder met gezag kan het contact met zijn kind niet verliezen omdat dat praktischer is.** Voor een verbod is een van de zware gronden van art. 1:377a lid 3 nodig; voor de verdeling van zorg niet. -/
theorem art1_253a_lid2_verbod (l : Nat) : Gezagsregeling.tijdelijkContactverbod.vaststelbaar {} { leeftijdKind := l } = false ∧ Gezagsregeling.zorgverdeling.vaststelbaar {} { leeftijdKind := l } = true ∧
    Gezagsregeling.tijdelijkContactverbod.vaststelbaar {} { leeftijdKind := l, ernstigNadeel := true } = true ∧
    Gezagsregeling.zorgverdeling.vaststelbaar { gezamenlijkGezag := false } { leeftijdKind := l } = false := by
  simp [Gezagsregeling.vaststelbaar, Ontzeggingsfeiten.ontzeggen]

/-- Art. 1:253a lid 4 met art. 1:377e: kan de rechtbank de verdeling van de zorg, door haar vastgesteld of door de ouders afgesproken, op verzoek van een ouder wijzigen? Bij gewijzigde omstandigheden of onjuiste gegevens. Was het contact verboden (`verbod`), dan ook zonder die
grond na een of twee jaar, zoals bij een ontzegging van omgang. -/
@[artikel "1:253a" 4]
def art1_253a_lid4_wijzigen (verbod : Option Ontzegging) (op : Dag) (omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool :=
  let grond := wijzigingsgrond omstandighedenGewijzigd onjuisteGegevens
  match verbod with
  | some o => o.wijzigbaar .ouder op grond
  | none => grond

/-- **Een gewone zorgverdeling staat vast tot er iets verandert, hoe lang het ook duurt; een contactverbod kan na een jaar opnieuw worden bekeken.** -/
theorem art1_253a_lid4_naEenJaar : (∀ op, art1_253a_lid4_wijzigen none op false false = false ∧ art1_253a_lid4_wijzigen none op true false = true) ∧
    art1_253a_lid4_wijzigen (some { gewijsde := Datum.nr ⟨2023, 2, 9⟩ }) (Datum.nr ⟨2024, 2, 9⟩) false false = false ∧
    art1_253a_lid4_wijzigen (some { gewijsde := Datum.nr ⟨2023, 2, 9⟩ }) (Datum.nr ⟨2024, 2, 10⟩) false false = true := by
  refine ⟨fun op => ⟨rfl, rfl⟩, by decide +kernel, by decide +kernel⟩

/-! ## De naam bij gezag met een ander (art. 1:253t lid 5) -/

/-- De namen waaruit bij een verzoek om gezag met een ander kan worden gekozen. -/
@[artikel "1:253t" 5]
structure Gezagsnaambronnen where
  /-- De geslachtsnaam van "de met het gezag belaste ouder". -/
  gezagsouder : Geslachtsnaam
  ander : Geslachtsnaam
  /-- Die van de andere ouder, als het kind die heeft. -/
  andereOuder : Option Geslachtsnaam := none
  deriving DecidableEq, Repr

/-- Art. 1:253t lid 5, eerste en tweede zin: welke naam verzocht kan worden: die "van de met het gezag belaste ouder of de ander, of van een ouder en de ander in een vrij te bepalen volgorde". Bij een combinatie is art. 1:5 lid 14 van overeenkomstige toepassing. "Een
ouder" is hier letterlijk gelezen: ook de naam van de ouder zonder gezag kan in de combinatie. -/
@[artikel "1:253t" 5]
def Gezagsnaambronnen.kan (n : Gezagsnaambronnen) (k : Geslachtsnaam) : Bool :=
  k == n.gezagsouder || k == n.ander || combinatie n.gezagsouder n.ander k || n.andereOuder.any (combinatie · n.ander k)

/-- Art. 1:253t lid 5: wordt de naam gewijzigd? De verzochte naam moet mogelijk zijn en er mag geen weigeringsgrond zijn. -/
@[artikel "1:253t" 5]
def Gezagsnaambronnen.toewijzen (n : Gezagsnaambronnen) (k : Geslachtsnaam) (leeftijdKind : Nat) (kindStemdeIn hoofdverzoekToegewezen belangVerzet : Bool) : Bool :=
  n.kan k && naamswijzigingBijGezag leeftijdKind kindStemdeIn hoofdverzoekToegewezen belangVerzet

/-- **Het kind kan De Vries Bakker gaan heten, maar van een dubbele naam gaat maar een deel mee, en de naam van alleen de vader zonder gezag kan zo niet worden gekozen.** Zonder instemming van een kind van twaalf gaat de wijziging niet door. -/
theorem art1_253t_lid5_namen :
    let n : Gezagsnaambronnen := { gezagsouder := ["De Vries", "Smit"], ander := ["Bakker"], andereOuder := some ["Jansen"] }
    n.kan ["De Vries", "Bakker"] = true ∧ n.kan ["Bakker", "Smit"] = true ∧ n.kan ["Bakker"] = true ∧ n.kan ["De Vries", "Smit", "Bakker"] = false ∧ n.kan ["Jansen"] = false ∧
      n.kan ["Jansen", "Bakker"] = true ∧ n.kan ["Jansen", "Smit"] = false ∧ n.toewijzen ["Bakker"] 12 false true false = false ∧ n.toewijzen ["Bakker"] 11 false true false = true ∧
      n.toewijzen ["Jansen"] 11 true true false = false := by decide

/-- **Is er geen andere ouder, dan zijn er maar twee namen om uit te kiezen**: die van de ouder met gezag en die van de ander. -/
@[artikel "1:253t" 5]
theorem art1_253t_lid5_geenAndereOuder : let n : Gezagsnaambronnen := { gezagsouder := ["De Vries"], ander := ["Bakker"] }
    n.kan ["Jansen", "Bakker"] = false ∧ n.kan ["Bakker", "De Vries"] = true ∧ n.kan ["De Vries"] = true := by decide

/-! ## De regeling tussen voogden (art. 1:282 lid 5) -/

/-- Art. 1:282 lid 5 met 1:253a lid 2: kan de rechtbank dit onderdeel voor twee voogden vaststellen? Lid 3, over het ouderschapsplan, heeft bij hen geen zin: de plicht van art. 1:247a rust op ouders. -/
@[artikel "1:282" 5]
def art1_282_regeling (r : Gezagsregeling) (gezamenlijk doorVoogd : Bool) (f : Ontzeggingsfeiten) : Bool := r.vaststelbaar { gezamenlijkGezag := gezamenlijk, doorOuder := doorVoogd } f

/-- Art. 1:282 lid 5 met 1:253a lid 4: kan de rechtbank die regeling op verzoek van een voogd wijzigen? -/
@[artikel "1:282" 5]
def art1_282_wijzigen (verbod : Option Ontzegging) (op : Dag) (omstandighedenGewijzigd onjuisteGegevens : Bool) : Bool := art1_253a_lid4_wijzigen verbod op omstandighedenGewijzigd onjuisteGegevens

/-- Art. 1:282 lid 5 met 1:253a lid 4 en 1:377g: kan de rechtbank op wens van het kind ambtshalve beslissen of wijzigen? -/
@[artikel "1:282" 5]
def art1_282_opWensKind (steltPrijsOp : Bool) (leeftijd : Nat) (redelijkeWaardering : Bool) : Bool := art1_377g_ambtshalve steltPrijsOp leeftijd redelijkeWaardering

/-- Art. 1:282 lid 5 met 1:253a lid 5: kan zij een dwangmiddel opleggen? Pas na een mislukt vergelijk. -/
@[artikel "1:282" 5]
def art1_282_dwangmiddel (vergelijkBeproefd vergelijkBereikt belangKindVerzet : Bool) : Bool := art1_253a_dwangmiddel vergelijkBeproefd vergelijkBereikt belangKindVerzet

/-- Art. 1:282 lid 5 met 1:253a lid 6: de uiterste dag voor de behandeling. -/
@[artikel "1:282" 5]
def art1_282_behandelenVoor (verzoek : Dag) : Dag := art1_253a_behandelenVoor verzoek

/-- **Twee voogden die het niet eens worden over waar het kind woont, krijgen binnen zes weken een zitting, zoals ouders.** Een contactverbod vraagt ook hier een zware grond, en een dwangsom eerst een poging tot een vergelijk. Ook een kind van twaalf onder voogdij kan de rechtbank zelf tot een beslissing brengen. -/
theorem art1_282_lid5_zoalsOuders (l : Nat) (op : Dag) (d : Bool) : art1_282_regeling .hoofdverblijfplaats true true { leeftijdKind := l } = true ∧ art1_282_regeling .tijdelijkContactverbod true true { leeftijdKind := l } = false ∧ art1_282_regeling .hoofdverblijfplaats false d { leeftijdKind := l } = false ∧
    art1_282_wijzigen none op false false = false ∧ art1_282_wijzigen none op true false = true ∧ art1_282_dwangmiddel false false d = false ∧ art1_282_dwangmiddel true false false = true ∧ art1_282_behandelenVoor (Datum.nr ⟨2026, 3, 1⟩) = Datum.nr ⟨2026, 4, 12⟩ ∧
    art1_282_opWensKind true 12 false = true ∧ art1_282_opWensKind true 11 false = false ∧ art1_282_opWensKind true 11 true = true ∧ art1_282_opWensKind false 12 true = false := by
  refine ⟨by simp [art1_282_regeling, Gezagsregeling.vaststelbaar], by simp [art1_282_regeling, Gezagsregeling.vaststelbaar, Ontzeggingsfeiten.ontzeggen], by simp [art1_282_regeling, Gezagsregeling.vaststelbaar], rfl, rfl, rfl, rfl, by decide +kernel, by decide, by decide, by decide, by decide⟩

/-! ## De naam bij gezamenlijke voogdij (art. 1:282 lid 7) -/

/-- De namen waaruit bij een verzoek om gezamenlijke voogdij kan worden gekozen. -/
@[artikel "1:282" 7]
structure Voogdnaambronnen where
  voogd : Geslachtsnaam
  medevoogd : Geslachtsnaam
  /-- "De oorspronkelijke geslachtsnaam van het kind." -/
  kind : Geslachtsnaam
  deriving DecidableEq, Repr

/-- Art. 1:282 lid 7, eerste en tweede zin: welke naam verzocht kan worden: die "van een van de voogden, van beide voogden of van een voogd en de oorspronkelijke geslachtsnaam van het kind, in een vrij te bepalen volgorde". Bij een combinatie is art. 1:5 lid 14 van overeenkomstige toepassing. -/
@[artikel "1:282" 7]
def Voogdnaambronnen.kan (n : Voogdnaambronnen) (k : Geslachtsnaam) : Bool :=
  k == n.voogd || k == n.medevoogd || combinatie n.voogd n.medevoogd k || combinatie n.voogd n.kind k || combinatie n.medevoogd n.kind k

/-- Art. 1:282 lid 7: wordt de naam gewijzigd? De verzochte naam moet mogelijk zijn en er mag geen weigeringsgrond zijn; `hoofdverzoekToegewezen`: `SamenVoogd.toewijsbaar`. -/
@[artikel "1:282" 7]
def Voogdnaambronnen.toewijzen (n : Voogdnaambronnen) (k : Geslachtsnaam) (leeftijdKind : Nat) (kindStemdeIn hoofdverzoekToegewezen belangVerzet : Bool) : Bool :=
  n.kan k && naamswijzigingBijGezag leeftijdKind kindStemdeIn hoofdverzoekToegewezen belangVerzet

/-- **Een kind onder gezamenlijke voogdij kan zijn eigen naam houden naast die van een voogd; bij een stiefouder kan dat alleen met de naam van een ouder.** Wordt de gezamenlijke voogdij geweigerd of stemt een kind van twaalf niet in, dan verandert de naam niet. -/
theorem art1_282_lid7_namen (s v : Bool) :
    let n : Voogdnaambronnen := { voogd := ["De Vries"], medevoogd := ["Bakker"], kind := ["Jansen", "Smit"] }
    n.kan ["De Vries"] = true ∧ n.kan ["Bakker"] = true ∧ n.kan ["Bakker", "De Vries"] = true ∧ n.kan ["Smit", "Bakker"] = true ∧ n.kan ["De Vries", "Jansen"] = true ∧ n.kan ["Jansen", "Smit"] = false ∧ n.kan ["Jansen", "Smit", "Bakker"] = false ∧ n.kan ["Klaassen"] = false ∧
      n.toewijzen ["Smit", "Bakker"] 12 true true false = true ∧ n.toewijzen ["Smit", "Bakker"] 12 false true false = false ∧ n.toewijzen ["Smit", "Bakker"] 11 false true false = true ∧ n.toewijzen ["Smit", "Bakker"] 11 s false v = false ∧ n.toewijzen ["Klaassen"] 11 s true v = false ∧
      (let stief : Gezagsnaambronnen := { gezagsouder := ["De Vries"], ander := ["Bakker"], andereOuder := some ["Jansen"] }; stief.kan ["Smit", "Bakker"] = false ∧ stief.kan ["Jansen", "Bakker"] = true) := by
  cases s <;> cases v <;> decide

/-! ## Levensonderhoud door de ander (art. 1:253w) -/

/-- Art. 1:253w, laatste zin: de bepalingen over levensonderhoud die voor de ander overeenkomstig gelden, met de leden als niet het hele artikel geldt. -/
@[artikel "1:253w"]
def art1_253w_artikelen : List (String × List Nat) :=
  [("1:392", [3]), ("1:395a", [1]), ("1:395b", []), ("1:397", []), ("1:398", []), ("1:399", []), ("1:400", []), ("1:401", [1, 4, 5]), ("1:402", []), ("1:402a", []), ("1:403", []), ("1:404", [1]), ("1:406", []), ("1:408", [])]

/-- Geldt dit lid voor het levensonderhoud van de ander? -/
@[artikel "1:253w"]
def art1_253w_vanToepassing (artikelnummer : String) (lid : Nat) : Bool := art1_253w_artikelen.any fun (a, leden) => a == artikelnummer && (leden.isEmpty || leden.contains lid)

/-- Art. 1:253w met art. 1:392 lid 3: wat de ander van de behoefte van het kind moet dekken, voor zover dat niet van een (gewezen) echtgenoot of partner van het kind kan worden verkregen, in eurocent. -/
@[artikel "1:253w"]
def art1_253w_behoefte (behoefte vanEchtgenoot : Nat) : Nat := if art1_253w_vanToepassing "1:392" 3 then art1_392_lid3_restbehoefte behoefte vanEchtgenoot else behoefte

/-- **De ander is onderhoudsplichtig als een ouder, met een paar verschillen**: de regels van art. 1:401 over een afgesproken termijn (lid 2 en 3) gelden niet, en de plicht om in huis te nemen, te matigen en te indexeren wel. Kan een echtgenoot van het kind alles betalen, dan
betaalt hij niets. -/
theorem art1_253w_wat (b e : Nat) (h : b ≤ e) : art1_253w_vanToepassing "1:401" 1 = true ∧ art1_253w_vanToepassing "1:401" 2 = false ∧ art1_253w_vanToepassing "1:401" 3 = false ∧
    art1_253w_vanToepassing "1:402a" 1 = true ∧ art1_253w_vanToepassing "1:399" 1 = true ∧ art1_253w_vanToepassing "1:395a" 2 = false ∧ art1_253w_vanToepassing "1:394" 1 = false ∧ art1_253w_behoefte b e = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hv : art1_253w_vanToepassing "1:392" 3 = true := by decide
  rw [art1_253w_behoefte, hv]
  exact (art1_392_lid3_exEerst b e h).1

/-- **Voor de stiefouder gelden van art. 1:401 alleen "eerste, vierde en vijfde lid" en van art. 1:404 alleen het "eerste lid".** -/
@[artikel "1:253w"]
theorem art1_253w_leden : (List.range 8).filter (art1_253w_vanToepassing "1:401") = [1, 4, 5] ∧ (List.range 5).filter (art1_253w_vanToepassing "1:404") = [1] := by decide

/-- **Een vader zonder gezag betaalt tot de 21ste verjaardag, hoe kort hij ook meezorgde; een stiefouder die twee jaar gezag had, na de breuk nog maar twee jaar** (art. 1:395a lid 1 tegenover 1:253w). Hier is het kind vijf als het gezag begint en zeven als het eindigt. -/
theorem art1_253w_vader (behoeftig : Bool) :
    let kind21 := Datum.nr ⟨2040, 1, 1⟩
    let einde : Stiefgezagseinde := { op := Datum.nr ⟨2026, 1, 1⟩, doorMeerderjarigheid := false }
    art1_253w_plichtig (Datum.nr ⟨2024, 1, 1⟩) kind21 (some einde) (Datum.nr ⟨2027, 12, 31⟩) = true ∧ art1_253w_plichtig (Datum.nr ⟨2024, 1, 1⟩) kind21 (some einde) (Datum.nr ⟨2028, 1, 2⟩) = false ∧
      Onderhoudsband.ouder.plichtig 9 behoeftig = true ∧ Onderhoudsband.ouder.plichtig 20 behoeftig = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> cases behoeftig <;> decide

end Wetgeving.BurgerlijkWetboek
