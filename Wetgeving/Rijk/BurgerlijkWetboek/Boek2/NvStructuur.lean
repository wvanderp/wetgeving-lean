import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.CooperatieToezicht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvToezicht

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 6: de structuurvennootschap (art. 2:153–2:164a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wanneer het regime geldt, wie commissaris kan zijn en welke besluiten goedkeuring vragen, staat in `Boek2/Structuurregime.lean`. De bv heeft in art. 2:262–2:274a vrijwel dezelfde regels.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vrijgesteld, verzwakt of volledig (art. 2:153 lid 3 en 2:155–2:157) -/

/-- De moeder van een grote vennootschap die daardoor geen opgaaf hoeft te doen (art. 2:153 lid 3 en 2:263 lid 3 onder a). -/
@[artikel "2:153" 3, artikel "2:263" 3]
inductive Vrijstellingsmoeder where
  /-- Een nv, bv, coöperatie of onderlinge waarop het structuurregime van toepassing is. -/
  | structuurrechtspersoon
  /-- Een Europese vennootschap met in haar statuten art. 2:158 lid 1–12, 2:159, 2:161, 2:161a en 2:164. -/
  | europeseVennootschapMetRegime
  /-- Een Europese coöperatie met in haar statuten art. 2:158 lid 1–12, 2:159, 2:161a en 2:164 (niet 2:161).
  `ontslagMetDerde`: de vergadering ontslaat toezichthouders bij volstrekte meerderheid met ten minste een derde van alle
  stemrechten. -/
  | europeseCooperatieMetRegime (ontslagMetDerde : Bool)
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:153 lid 3 en 2:263 lid 3, onder a: de afhankelijke maatschappij van deze moeder is vrijgesteld. Art. 2:263
noemt de Europese vormen niet. -/
@[artikel "2:153" 3, artikel "2:263" 3]
def Vrijstellingsmoeder.steltVrij (m : Vrijstellingsmoeder) (dochterIsBv : Bool) : Bool := match m with
  | .structuurrechtspersoon => true
  | .europeseVennootschapMetRegime => !dochterIsBv
  | .europeseCooperatieMetRegime ontslagMetDerde => ontslagMetDerde && !dochterIsBv
  | .andere => false

/-- Waarom een grote vennootschap geen opgaaf hoeft te doen (art. 2:153 lid 3). -/
@[artikel "2:153" 3]
inductive Structuurvrijstelling where
  /-- a: zij is een afhankelijke maatschappij (art. 2:152) van deze moeder; zie `Structuurvrijstelling.vanMoeder`. -/
  | afhankelijkVan (moeder : Vrijstellingsmoeder) (afhankelijk : Bool)
  /-- b: zij beheert en financiert alleen groepsmaatschappijen en deelnemingen. `binnen`, `totaal`: werknemers van haar en de groep in Nederland en overal. -/
  | internationaleHolding (alleenBeheer : Bool) (binnen totaal : Nat)
  /-- c: zij verleent (vrijwel) alleen diensten aan "een vennootschap als bedoeld onder b" en haar groep. De andere gegevens
  zijn die van de holding, zoals onder b. -/
  | dienstverlenerHolding (alleenDiensten holdingAlleenBeheer : Bool) (binnen totaal : Nat)
  /-- d: samenwerkingsverband: structuurrechtspersonen (of hun afhankelijke maatschappijen) hebben samen zoveel van het kapitaal. `regeling`: "volgens een onderlinge regeling tot samenwerking". -/
  | samenwerking (deelnemers kapitaal geplaatst : Nat) (regeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:152 en 2:153 lid 3 onder a: vennootschap `nr` in dit concern onder `moeder`: afhankelijk is wie volgens
art. 2:152 van haar afhangt. `ingeschreven`: vennootschappen met een onderneming in het handelsregister. -/
@[artikel "2:152", artikel "2:153" 3]
def Structuurvrijstelling.vanMoeder (c : Concern) (ingeschreven : List Nat) (moeder nr : Nat)
    (soort : Vrijstellingsmoeder) : Structuurvrijstelling :=
  .afhankelijkVan soort ((c.afhankelijke true ingeschreven moeder).contains nr)

/-- Art. 2:153 lid 3: de vrijstelling geldt. `isBv`: het gaat om een bv (art. 2:263 lid 3). -/
@[artikel "2:153" 3]
def Structuurvrijstelling.geldt (v : Structuurvrijstelling) (isBv : Bool := false) : Bool := match v with
  | .afhankelijkVan m a => a && m.steltVrij isBv
  | .internationaleHolding b n t => b && decide (2 * n < t)
  | .dienstverlenerHolding d b n t => d && b && decide (2 * n < t)
  | .samenwerking d k g regeling => regeling && decide (2 ≤ d ∧ g ≤ 2 * k)

/-- Art. 2:153 lid 2 en 3: de vennootschap moet opgaaf doen: zij is groot en niet vrijgesteld. -/
@[artikel "2:153" 2, artikel "2:153" 3]
def art2_153_opgaafplicht (s : Structuurstand) (grensbedrag : Nat) (vrijstellingen : List Structuurvrijstelling)
    (isBv : Bool := false) : Bool := s.groot grensbedrag && !vrijstellingen.any (·.geldt isBv)

/-- Wie de aandelen heeft, voor het verzwakte regime (art. 2:155 en 2:155a). -/
@[artikel "2:155" 1, artikel "2:155" 2, artikel "2:155a" 1]
inductive Structuureigenaar where
  /-- Art. 2:155: buitenlandse rechtspersonen (alleen, samen, of met een structuurrechtspersoon) met zoveel kapitaal, ook
  via afhankelijke maatschappijen. `moeders`: van elke buitenlandse rechtspersoon de werknemers in Nederland en overal, met
  haar groepsmaatschappijen (lid 3). `binnen`, `totaal`: die van de vennootschap en alle rechtspersonen samen (lid 2).
  `structuurpartners`: het aantal structuurrechtspersonen dat meedoet (lid 1 onder c). `regeling`: zij houden de aandelen
  "volgens een onderlinge regeling tot samenwerking". -/
  | buitenlandsConcern (kapitaal geplaatst : Nat) (moeders : List (Nat × Nat)) (binnen totaal : Nat)
      (structuurpartners : Nat := 0) (regeling : Bool := false)
  /-- Art. 2:155a lid 1 onder a: zoveel mensen met samen zoveel kapitaal, al dan niet volgens een onderlinge regeling. -/
  | mensen (kapitaal geplaatst : Nat) (deelnemers : Nat := 1) (regeling : Bool := false)
  /-- Onder b: zoveel stichtingen, verenigingen of publiekrechtelijke rechtspersonen, voor eigen rekening. -/
  | stichtingVerenigingOfOverheid (kapitaal geplaatst : Nat) (deelnemers : Nat := 1) (regeling : Bool := false)
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:155 lid 1 en 2:155a lid 1: één deelnemer telt altijd; twee of meer tellen alleen samen "volgens een onderlinge
regeling tot samenwerking". -/
@[artikel "2:155" 1, artikel "2:155a" 1]
def samenGehouden (deelnemers : Nat) (regeling : Bool) : Bool := deelnemers == 1 || (decide (2 ≤ deelnemers) && regeling)

/-- Art. 2:155 en 2:155a: art. 2:162 en 2:164a lid 2 gelden niet: de algemene vergadering blijft de bestuurders benoemen. Bij een buitenlands concern is de helft van het kapitaal genoeg. Van elke buitenlandse rechtspersoon werken de "werknemers in meerderheid buiten Nederland" (lid 1), en alles
samen niet in meerderheid in Nederland (lid 2). Bij mensen, stichtingen en overheden moet het om het hele kapitaal gaan. -/
@[artikel "2:155" 1, artikel "2:155" 2, artikel "2:155" 3, artikel "2:155a" 1]
def Structuureigenaar.verzwakt : Structuureigenaar → Bool
  | .buitenlandsConcern k g ms n t partners regeling =>
    decide (g ≤ 2 * k ∧ 2 * n ≤ t) && !ms.isEmpty && (ms.all fun (b, alle) => decide (2 * b < alle)) &&
      samenGehouden (ms.length + partners) regeling
  | .mensen k g d regeling | .stichtingVerenigingOfOverheid k g d regeling => decide (g ≤ k) && samenGehouden d regeling
  | .anders => false

/-- Wie met de mens van art. 2:155a gelijkstaat. -/
@[artikel "2:155a" 2]
inductive Familielid where
  | echtgenootOfPartner
  /-- Een bloedverwant na zijn overlijden, met de dag waarop zij een onderlinge regeling aangingen. -/
  | bloedverwant (v : Verwantschap) (overleden : Dag) (regeling : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 2:155a lid 2: gelijkgesteld: de partner, en bloedverwanten in rechte lijn die binnen zes maanden na het overlijden een regeling tot samenwerking maakten. -/
@[artikel "2:155a" 2]
def Familielid.gelijkgesteld : Familielid → Bool
  | .echtgenootOfPartner => true
  | .bloedverwant v o r => v.rechteLijn && r.any fun d => decide (o ≤ d ∧ d ≤ Kalender.maandenLater o 6)

/-- Hoe streng het structuurregime voor een nv is. -/
@[artikel "2:154" 1, artikel "2:155" 1, artikel "2:157" 1, artikel "2:157" 2]
inductive Regimesterkte where
  | geen
  /-- Commissarissen volgens art. 2:158–2:161a, maar de vergadering benoemt het bestuur. -/
  | verzwakt
  | volledig
  deriving DecidableEq, Repr

/-- Art. 2:153 lid 3 en 2:154 lid 1 en 2: het regime is op deze dag verplicht. `doorhaling`: de dag waarop de opgaaf is
doorgehaald omdat de vennootschap is vrijgesteld, met de vrijstellingen. Leeskeuze, naar de letter: een vrijstelling heft
alleen "De verplichting tot het doen van een opgaaf" op; het regime geldt zolang de opgaaf "is ingeschreven" en eindigt bij
deze doorhaling. De uitloop van drie jaar geldt alleen als is doorgehaald omdat art. 2:153 lid 2 niet meer is vervuld
(`Structuuropgaaf.doorgehaald`). Andere lezing: een vrijstelling beëindigt het regime meteen. -/
@[artikel "2:153" 3, artikel "2:154" 1, artikel "2:154" 2]
def structuurregimeVerplicht (opgaaf : Option Structuuropgaaf) (doorhaling : Option (Dag × List Structuurvrijstelling))
    (op : Dag) (isBv : Bool := false) : Bool :=
  opgaaf.any (·.regimeGeldt op) && !doorhaling.any fun (d, vs) => decide (d ≤ op) && vs.any (·.geldt isBv)

/-- Art. 2:154, 2:155, 2:155a en 2:157: de sterkte op deze dag. Vrijwillig kan zij het volledige of het verzwakte regime kiezen, zolang zij of een afhankelijke maatschappij een ondernemingsraad heeft (`raden`); onder het verzwakte regime kan zij art. 2:162 alsnog overnemen (art. 2:157 lid 2).
`vrijwillig`: in de statuten gekozen, met of zonder art. 2:162. `doorhaling`: zie `structuurregimeVerplicht`. -/
@[artikel "2:154" 1, artikel "2:155" 1, artikel "2:155a" 1, artikel "2:157" 1, artikel "2:157" 2]
def regimesterkte (opgaaf : Option Structuuropgaaf) (doorhaling : Option (Dag × List Structuurvrijstelling))
    (e : Structuureigenaar) (vrijwillig : Option Bool)
    (raden : List Raadsonderneming) (op : Dag) (isBv : Bool := false) : Regimesterkte :=
  if structuurregimeVerplicht opgaaf doorhaling op isBv then (if e.verzwakt && !vrijwillig.getD false then .verzwakt else .volledig)
  else if !vrijwilligRegimeGeldt vrijwillig.isSome raden op then .geen
  else match vrijwillig with
    | some true => .volledig
    | some false => .verzwakt
    | none => .geen

/-- **Is de moeder een buitenlands concern, dan houden de aandeelhouders het recht om de directie te kiezen**, tenzij het meeste personeel in Nederland werkt. Een familie moet daarvoor alle aandelen hebben. Een nv onder een structuurvennootschap is vrij zodra haar opgaaf is doorgehaald. -/
theorem art2_155_moeder : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }; let d := Datum.nr ⟨2026, 1, 1⟩
    let or : List Raadsonderneming := [⟨{ personen := 60 }, true⟩]
    let sterkte (e : Structuureigenaar) := regimesterkte (some o) none e none or d
    sterkte .anders = .volledig ∧ sterkte (.buitenlandsConcern 50 100 [(30, 80)] 40 100) = .verzwakt ∧
    sterkte (.buitenlandsConcern 50 100 [(30, 80)] 51 100) = .volledig ∧
    sterkte (.buitenlandsConcern 49 100 [(30, 80)] 40 100) = .volledig ∧
    sterkte (.mensen 100 100) = .verzwakt ∧ sterkte (.mensen 99 100) = .volledig ∧
    sterkte (.stichtingVerenigingOfOverheid 100 100) = .verzwakt ∧
    sterkte (.stichtingVerenigingOfOverheid 99 100) = .volledig ∧
    regimesterkte (some o) (some (d, [.afhankelijkVan .structuurrechtspersoon true])) .anders none or d = .geen ∧
    regimesterkte (some o) none (.mensen 100 100) (some true) or d = .volledig ∧
    regimesterkte none none .anders (some false) or d = .verzwakt ∧
    regimesterkte none none .anders (some true) or d = .volledig ∧ regimesterkte none none .anders none or d = .geen ∧
    regimesterkte (some o) (some (d, [.internationaleHolding false 0 100])) .anders none or d = .volledig := by
  decide +kernel

/-- **Wie een structuurvennootschap als moeder krijgt, hoeft geen opgaaf meer te doen, maar houdt het regime tot de oude
opgaaf is doorgehaald.** Dan is het meteen afgelopen. Wie te klein is geworden, zit er na de doorhaling nog drie jaar aan
vast. -/
theorem art2_154_vrijgesteldMaarIngeschreven : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    let d := Datum.nr ⟨2026, 1, 1⟩; let vs := [Structuurvrijstelling.afhankelijkVan .structuurrechtspersoon true]
    let s : Structuurstand := { vermogen := 100, raden := [.wet], werknemersInNederland := 100 }
    art2_153_opgaafplicht s 100 [] = true ∧ art2_153_opgaafplicht s 100 vs = false ∧
    art2_153_opgaafplicht s 101 [] = false ∧
    structuurregimeVerplicht (some o) none d = true ∧ structuurregimeVerplicht (some o) (some (d + 1, vs)) d = true ∧
    structuurregimeVerplicht (some o) (some (d, .internationaleHolding false 0 9 :: vs)) d = false ∧
    structuurregimeVerplicht (some o) (some (d, vs)) d = false ∧ structuurregimeVerplicht none none d = false ∧
    structuurregimeVerplicht (some { o with doorgehaald := some d }) none (d + 1) = true ∧
    structuurregimeVerplicht (some { o with doorgehaald := some d }) none (Datum.nr ⟨2029, 1, 1⟩) = false := by
  decide +kernel

/-- **Twee neven met samen alle aandelen tellen alleen als zij een samenwerking hebben afgesproken**, en twee stichtingen of
twee buitenlandse concerns ook. Ook een buitenlandse moeder met een structuurvennootschap als partner heeft zo'n regeling
nodig. -/
theorem art2_155_onderlingeRegeling (r : Bool) :
    (Structuureigenaar.mensen 100 100 2 r).verzwakt = r ∧
    (Structuureigenaar.stichtingVerenigingOfOverheid 100 100 2 r).verzwakt = r ∧
    (Structuureigenaar.mensen 100 100 1 r).verzwakt = true ∧
    (Structuureigenaar.stichtingVerenigingOfOverheid 100 100 1 r).verzwakt = true ∧
    (Structuureigenaar.mensen 100 100 0 r).verzwakt = false ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(1, 9), (1, 9)] 2 18 0 r).verzwakt = r ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(1, 9)] 2 18 1 r).verzwakt = r ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(1, 9)] 2 18 0 r).verzwakt = true ∧
    (Structuurvrijstelling.samenwerking 2 50 100 r).geldt = r := by cases r <;> decide

/-- **Een Nederlandse moeder maakt het regime niet lichter, ook niet als het personeel van de dochter in het buitenland
zit.** Elke buitenlandse moeder moet zelf de meeste mensen buiten Nederland hebben; precies de helft is te weinig. -/
theorem art2_155_nederlandseMoeder :
    (Structuureigenaar.buitenlandsConcern 50 100 [(60, 100)] 60 200).verzwakt = false ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(40, 100)] 40 200).verzwakt = true ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(50, 100)] 50 100).verzwakt = false ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(40, 100), (60, 100)] 100 300 0 true).verzwakt = false ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [] 0 100).verzwakt = false := by decide

/-- **Verdwijnt de ondernemingsraad, dan is het gekozen regime weg, ook als het nog in de statuten staat.** Het verplichte
regime hangt daar niet van af, en wie onder het verzwakte regime art. 2:162 overnam, houdt dat. -/
theorem art2_157_zonderRaad : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    let d := Datum.nr ⟨2026, 1, 1⟩; let weg : List Raadsonderneming := [⟨{ personen := 60 }, false⟩]
    regimesterkte none none .anders (some true) weg d = .geen ∧
    regimesterkte none none .anders (some false) [] d = .geen ∧
    regimesterkte (some o) none .anders none weg d = .volledig ∧
    regimesterkte (some o) none (.mensen 100 100) (some true) weg d = .volledig := by decide +kernel

/-- **Een Europese moeder maakt een nv vrij en een bv niet, en alleen als de nv echt van haar afhangt.** Een Europese
coöperatie moet haar toezichthouders ook met een derde van de stemrechten kunnen ontslaan. Wie diensten verleent aan een
holding met de meeste mensen in Nederland, is niet vrij. -/
theorem art2_153_lid3_moeder : let vrij (nr : Nat) (m : Vrijstellingsmoeder) (isBv : Bool) :=
      (Structuurvrijstelling.vanMoeder voorbeeldAfhankelijk [3] 1 nr m).geldt isBv
    vrij 2 .structuurrechtspersoon false = true ∧ vrij 2 .structuurrechtspersoon true = true ∧
    vrij 3 .structuurrechtspersoon false = true ∧ vrij 9 .structuurrechtspersoon false = false ∧ vrij 2 .andere false = false ∧
    vrij 2 .europeseVennootschapMetRegime false = true ∧ vrij 2 .europeseVennootschapMetRegime true = false ∧
    vrij 2 (.europeseCooperatieMetRegime true) false = true ∧
    vrij 2 (.europeseCooperatieMetRegime false) false = false ∧
    vrij 2 (.europeseCooperatieMetRegime true) true = false ∧
    (Structuurvrijstelling.dienstverlenerHolding true true 49 100).geldt = true ∧
    (Structuurvrijstelling.dienstverlenerHolding true true 50 100).geldt = false ∧
    (Structuurvrijstelling.dienstverlenerHolding true false 0 100).geldt = false ∧
    (Structuurvrijstelling.dienstverlenerHolding false true 0 100).geldt = false := by decide

/-- De artikelen waarvan de minister ontheffing kan geven: "een of meer der artikelen 158-164" (art. 2:156), en bij de bv
268–274 (art. 2:266). Vervallen artikelen staan er niet bij. -/
@[artikel "2:156", artikel "2:266"]
def ontheffingsartikelen (isBv : Bool) : List String :=
  if isBv then ["2:268", "2:269", "2:270", "2:271", "2:271a", "2:272", "2:274"]
  else ["2:158", "2:159", "2:160", "2:160a", "2:161", "2:161a", "2:162", "2:164"]

/-- Art. 2:156 en 2:266: dit artikel geldt voor de vennootschap niet meer: de minister gaf er ontheffing van, en dat kon.
Van een ander artikel, zoals de plicht tot opgaaf, kan hij geen ontheffing geven. -/
@[artikel "2:156", artikel "2:266"]
def art2_156_ontheven (isBv : Bool) (ontheven : List String) (opVerzoek serGehoord ingetrokken binnenBeperkingen : Bool)
    (nummer : String) : Bool :=
  let alle := ontheffingsartikelen isBv
  alle.contains nummer &&
    !(artikelenNaOntheffing alle ontheven opVerzoek serGehoord ingetrokken binnenBeperkingen).contains nummer

/-- **De minister kan de goedkeuring van grote besluiten schrappen, maar niet de opgaaf bij het handelsregister.** -/
theorem art2_156_opgaaf : art2_156_ontheven false ["2:153", "2:164"] true true false true "2:164" = true ∧
    art2_156_ontheven false ["2:153", "2:164"] true true false true "2:153" = false ∧
    art2_156_ontheven false ["2:153", "2:164"] true true false true "2:162" = false ∧
    art2_156_ontheven false ["2:164"] true false false true "2:164" = false ∧
    art2_156_ontheven true ["2:274"] true true false true "2:274" = true ∧
    art2_156_ontheven true ["2:164"] true true false true "2:164" = false ∧
    ["2:158", "2:159", "2:160", "2:160a", "2:161", "2:161a", "2:162", "2:164"].all (fun a =>
      art2_156_ontheven false [a] true true false true a) = true ∧
    ["2:268", "2:269", "2:270", "2:271", "2:271a", "2:272", "2:274"].all (fun a =>
      art2_156_ontheven true [a] true true false true a) = true := by decide

/-- **Precies de helft van het personeel in Nederland is voor een holding te veel**: de meerderheid moet in het buitenland werken. Twee structuurconcerns met samen de helft van een dochter maken haar vrij, één niet. Kinderen kunnen het familiebedrijf in het lichte regime houden, neven niet. -/
theorem art2_153_lid3_holding : let d := Datum.nr ⟨2026, 3, 1⟩
    (Structuurvrijstelling.internationaleHolding true 49 100).geldt = true ∧
    (Structuurvrijstelling.internationaleHolding true 50 100).geldt = false ∧
    (Structuurvrijstelling.internationaleHolding false 0 100).geldt = false ∧
    (Structuurvrijstelling.internationaleHolding true 0 100).geldt true = true ∧
    (Structuurvrijstelling.samenwerking 2 50 100 true).geldt = true ∧
    (Structuurvrijstelling.samenwerking 1 100 100 true).geldt = false ∧
    (Structuurvrijstelling.samenwerking 2 49 100 true).geldt = false ∧
    (Structuureigenaar.buitenlandsConcern 50 100 [(40, 100)] 100 200).verzwakt = true ∧
    Familielid.echtgenootOfPartner.gelijkgesteld = true ∧
    (Familielid.bloedverwant ⟨0, 1⟩ d (some (Datum.nr ⟨2026, 9, 1⟩))).gelijkgesteld = true ∧ (Familielid.bloedverwant ⟨0, 1⟩ d (some (Datum.nr ⟨2026, 9, 2⟩))).gelijkgesteld = false ∧ (Familielid.bloedverwant ⟨0, 1⟩ d none).gelijkgesteld = false ∧
    (Familielid.bloedverwant ⟨2, 2⟩ d (some d)).gelijkgesteld = false ∧ (Familielid.bloedverwant ⟨0, 1⟩ d (some (d - 1))).gelijkgesteld = false := by decide +kernel

/-! ## Het regime weer verlaten (art. 2:154 lid 4–7) -/

/-- Hoe een vennootschap er op een dag voor staat, voor het voorstel van art. 2:154 lid 4. -/
@[artikel "2:154" 4]
structure Structuurtoestand where
  op : Dag
  opgaaf : Option Structuuropgaaf
  /-- Zie `structuurregimeVerplicht`. -/
  doorhaling : Option (Dag × List Structuurvrijstelling) := none
  vrijstellingen : List Structuurvrijstelling := []
  eigenaar : Structuureigenaar := .anders
  deriving DecidableEq, Repr

/-- Art. 2:154 lid 4: aan welke voorwaarden zij voldoet: die van art. 2:153 lid 3, 2:154 lid 2 (de drie jaar na doorhaling
zijn voorbij), 2:155 en 2:155a. -/
@[artikel "2:154" 4]
def Structuurtoestand.voorwaarden (t : Structuurtoestand) (isBv : Bool := false) : List Bool :=
  let concern := match t.eigenaar with
    | .buitenlandsConcern .. => true
    | _ => false
  [t.vrijstellingen.any (·.geldt isBv), t.opgaaf.any fun o => o.doorgehaald.isSome && !o.regimeGeldt t.op,
    concern && t.eigenaar.verzwakt, !concern && t.eigenaar.verzwakt]

/-- Art. 2:154 lid 4: het bestuur moet een voorstel doen: het regime was op de vennootschap "van toepassing", en zij "gaat
voldoen aan de voorwaarden bedoeld in de artikelen 153 lid 3, 154 lid 2, 155 of 155a": aan een ervan voldeed zij eerst niet
en nu wel. Of zij het regime ook vrijwillig in haar statuten heeft, maakt niet uit. Leeskeuze: is het alleen vrijwillig
(art. 2:157), dan is het niet "van toepassing" in deze zin. -/
@[artikel "2:154" 4]
def art2_154_lid4_voorstelNodig (eerst nu : Structuurtoestand) (isBv : Bool := false) : Bool :=
  structuurregimeVerplicht eerst.opgaaf eerst.doorhaling eerst.op isBv &&
    ((eerst.voorwaarden isBv).zip (nu.voorwaarden isBv)).any fun (e, n) => !e && n

/-- Art. 2:154 lid 4: het bestuur deed het voorstel op tijd: "In de eerstvolgende vergadering nadat" de vennootschap aan die
voorwaarden ging voldoen (`sinds`). -/
@[artikel "2:154" 4]
def art2_154_lid4_opTijd (sinds : Dag) (vergaderingen : List Dag) (voorgesteld : Option Dag) : Bool :=
  voorgesteld.isSome && voorgesteld == (vergaderingen.filter (sinds < ·)).min?

/-- Wat het bestuur kan voorstellen (art. 2:154 lid 4). -/
@[artikel "2:154" 4]
inductive Regimevoorstel where
  /-- De statuten regelen de raad "zonder toepassing van" het regime. -/
  | loslaten
  /-- "deze artikelen geheel of met uitzondering van artikel 162 te blijven toepassen". -/
  | behouden (metArt162 : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:154 lid 4: wat een aangenomen voorstel betekent voor `regimesterkte`: het vrijwillig gekozen regime. -/
@[artikel "2:154" 4]
def Regimevoorstel.vrijwillig : Regimevoorstel → Option Bool
  | .loslaten => none
  | .behouden m => some m

/-- Wat er gebeurt als een structuurvennootschap onder een vrijstelling of het verzwakte regime komt te vallen. -/
@[artikel "2:154" 4, artikel "2:154" 5]
structure Regimekeuze where
  /-- De stemming over het voorstel van lid 4, en de dag ervan. -/
  stemming : Stemming
  besloten : Dag
  /-- Lid 5: de dag waarop het voorstel tot statutenwijziging aan de vergadering is voorgelegd, en de stemming daarover. -/
  statutenvoorstel : Option (Dag × Stemming) := none
  deriving DecidableEq, Repr

/-- Art. 2:154 lid 4: het besluit is genomen, met een volstrekte meerderheid; de statuten kunnen daar niets aan toevoegen. Kwam het voorstel te laat, dan is het besluit niet minder genomen. -/
@[artikel "2:154" 4]
def Regimekeuze.genomen (k : Regimekeuze) (_statutenVragenMeer : Bool) : Bool := k.stemming.volstrekt

/-- Art. 2:154 lid 5, eerste en derde zin: de vergadering heeft de statuten op deze dag gewijzigd. "De laatste twee zinnen
van lid 4 zijn van overeenkomstige toepassing": ook hier is een volstrekte meerderheid genoeg, wat de statuten ook vragen. -/
@[artikel "2:154" 5]
def Regimekeuze.statutenGewijzigd (k : Regimekeuze) (_statutenVragenMeer : Bool) (op : Dag) : Bool :=
  k.statutenvoorstel.any fun (d, s) => decide (k.besloten ≤ d ∧ d ≤ op) && s.volstrekt

/-- Art. 2:154 lid 5: het bestuur legde het voorstel "Uiterlijk twaalf maanden nadat het besluit … is genomen" voor. -/
@[artikel "2:154" 5]
def Regimekeuze.voorstelOpTijd (k : Regimekeuze) : Bool :=
  k.statutenvoorstel.any fun (d, _) => decide (k.besloten ≤ d ∧ d ≤ Kalender.maandenLater k.besloten 12)

/-- Art. 2:154 lid 5, tweede zin: de ondernemingskamer kan op deze dag de statuten vaststellen: het besluit van lid 4 is
genomen en "de algemene vergadering [neemt] geen besluit tot statutenwijziging". Leeskeuze: dat staat vast als zij het
voorstel heeft verworpen, of als de twaalf maanden voorbij zijn. Andere lezing: altijd pas na twaalf maanden. Een voorstel van vóór het
besluit van lid 4 telt niet. -/
@[artikel "2:154" 5]
def Regimekeuze.kamerKanVaststellen (k : Regimekeuze) (op : Dag) : Bool :=
  k.genomen false && !k.statutenGewijzigd false op &&
    (k.statutenvoorstel.any (fun (d, _) => decide (k.besloten ≤ d ∧ d ≤ op)) || decide (Kalender.maandenLater k.besloten 12 < op))

/-- Wie de ondernemingskamer vraagt de statuten vast te stellen (art. 2:154 lid 6). -/
@[artikel "2:154" 6]
inductive Statutenverzoeker where
  /-- Een aangewezen vertegenwoordiger van het bestuur of de raad van commissarissen. -/
  | vertegenwoordigerBestuurOfRaad
  | houder (a : Agendaverzoek)
  | ondernemingsraad
  deriving DecidableEq, Repr

/-- Art. 2:154 lid 6: hij is bevoegd: ook wie een onderwerp op de agenda kan zetten (art. 2:114a). -/
@[artikel "2:154" 6]
def Statutenverzoeker.bevoegd : Statutenverzoeker → Bool
  | .vertegenwoordigerBestuurOfRaad => true
  | .houder a => a.genoeg
  | .ondernemingsraad => false

/-- Art. 2:154 lid 5 en 6: de ondernemingskamer stelt op verzoek van deze persoon de statuten vast. -/
@[artikel "2:154" 5, artikel "2:154" 6]
def Regimekeuze.kamerStelStatutenVast (k : Regimekeuze) (verzoeker : Statutenverzoeker) (op : Dag) : Bool :=
  k.kamerKanVaststellen op && verzoeker.bevoegd

/-- Art. 2:154 lid 7, tweede zin: de griffier legt een afschrift van de beschikking neer bij het handelsregister. -/
@[artikel "2:154" 7]
def art2_154_lid7_neergelegd (beschikkingGegeven afschriftNeergelegd : Bool) : Bool := !beschikkingGegeven || afschriftNeergelegd

/-- **Lukt het de aandeelhouders niet om de statuten aan te passen, dan schrijft de rechter ze.** Drie procent van het kapitaal kan dat vragen, de ondernemingsraad niet. Een zwaardere meerderheid in de statuten houdt de keuze niet tegen. -/
theorem art2_154_rechterSchrijft : let d := Datum.nr ⟨2026, 5, 1⟩; let u := Datum.nr ⟨2027, 5, 1⟩
    let ja : Stemming := { voor := 51, uitgebracht := 100 }; let nee : Stemming := { voor := 50, uitgebracht := 100 }
    let k : Regimekeuze := { stemming := ja, besloten := d, statutenvoorstel := some (u, nee) }
    let stil : Regimekeuze := { k with statutenvoorstel := none }
    let h (n : Nat) : Statutenverzoeker := .houder { kapitaal := n, geplaatst := 100, ontvangen := d }
    k.genomen true = true ∧ ({ k with stemming := nee } : Regimekeuze).genomen false = false ∧
    k.kamerStelStatutenVast (h 3) u = true ∧ k.kamerStelStatutenVast (h 2) u = false ∧
    k.kamerStelStatutenVast .ondernemingsraad u = false ∧
    k.kamerStelStatutenVast .vertegenwoordigerBestuurOfRaad u = true ∧
    k.kamerKanVaststellen (u - 1) = false ∧ stil.kamerKanVaststellen (d + 1) = false ∧
    stil.kamerKanVaststellen u = false ∧ stil.kamerKanVaststellen (u + 1) = true ∧
    ({ stil with stemming := nee } : Regimekeuze).kamerKanVaststellen (u + 1) = false ∧
    ({ k with statutenvoorstel := some (u, ja) } : Regimekeuze).kamerKanVaststellen (u + 1) = false ∧
    ({ k with statutenvoorstel := some (u, ja) } : Regimekeuze).statutenGewijzigd true u = true ∧
    k.voorstelOpTijd = true ∧ ({ k with statutenvoorstel := some (u + 1, ja) } : Regimekeuze).voorstelOpTijd = false ∧
    ({ k with statutenvoorstel := some (d - 1, ja) } : Regimekeuze).voorstelOpTijd = false ∧
    ({ k with statutenvoorstel := some (d, ja) } : Regimekeuze).voorstelOpTijd = true ∧ stil.voorstelOpTijd = false ∧
    ({ k with statutenvoorstel := some (d - 1, nee) } : Regimekeuze).kamerKanVaststellen (d + 1) = false ∧
    ({ k with statutenvoorstel := some (d, nee) } : Regimekeuze).kamerKanVaststellen (d + 1) = true ∧
    ({ k with statutenvoorstel := some (d - 1, ja) } : Regimekeuze).statutenGewijzigd false u = false ∧
    ({ k with statutenvoorstel := some (d, ja) } : Regimekeuze).statutenGewijzigd false d = true ∧
    art2_154_lid7_neergelegd true false = false ∧ art2_154_lid7_neergelegd false false = true ∧ art2_154_lid7_neergelegd true true = true := by decide +kernel

/-- **Wordt een familie enig aandeelhouder, dan legt het bestuur in de eerste vergadering daarna de keuze voor.** Kiest de
vergadering voor behoud met art. 2:162, dan blijft het regime zo streng als het was; laat zij los, dan geldt wat de wet
nog verplicht. Gold het regime al vrijwillig in de statuten, dan komt het voorstel er toch. -/
theorem art2_154_lid4_familie : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    let d := Datum.nr ⟨2026, 1, 1⟩; let or : List Raadsonderneming := [⟨{ personen := 60 }, true⟩]
    let na (v : Regimevoorstel) := regimesterkte (some o) none (.mensen 100 100) v.vrijwillig or d
    let vrij (v : Regimevoorstel) :=
      regimesterkte (some o) (some (d, [.afhankelijkVan .structuurrechtspersoon true])) .anders v.vrijwillig or d
    let eerst : Structuurtoestand := { op := d, opgaaf := some o }
    regimesterkte (some o) none .anders (some true) or d = .volledig ∧
    art2_154_lid4_voorstelNodig eerst { eerst with eigenaar := .mensen 100 100 } = true ∧
    na .loslaten = .verzwakt ∧ na (.behouden true) = .volledig ∧ na (.behouden false) = .verzwakt ∧
    vrij .loslaten = .geen ∧ vrij (.behouden true) = .volledig ∧ vrij (.behouden false) = .verzwakt ∧
    art2_154_lid4_opTijd d [d, d + 90, d + 30] (some (d + 30)) = true ∧
    art2_154_lid4_opTijd d [d, d + 90, d + 30] (some (d + 90)) = false ∧
    art2_154_lid4_opTijd d [d, d + 30] (some d) = false ∧ art2_154_lid4_opTijd d [] none = false := by decide +kernel

/-- **Het voorstel hoort bij vier gebeurtenissen, niet bij elk regime dat wegvalt.** Verdwijnt alleen de ondernemingsraad
onder een vrijwillig regime, dan hoeft het bestuur niets voor te leggen. Een structuurmoeder, een buitenlands concern, een
familie of het einde van de drie jaar na doorhaling vragen wel een voorstel, maar alleen als het nieuw is. -/
theorem art2_154_lid4_gebeurtenissen : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    let d := Datum.nr ⟨2026, 1, 1⟩; let e : Structuurtoestand := { op := d, opgaaf := some o }
    let moeder : Structuurtoestand := { e with vrijstellingen := [.afhankelijkVan .europeseVennootschapMetRegime true] }
    let concern : Structuurtoestand := { e with eigenaar := .buitenlandsConcern 50 100 [(1, 9)] 2 18 }
    let familie : Structuurtoestand := { e with eigenaar := .mensen 100 100 }
    let klein : Structuurtoestand := { e with opgaaf := some { o with doorgehaald := some d } }
    let or : List Raadsonderneming := [⟨{ personen := 60 }, true⟩]
    let vrij : Structuurtoestand := { op := d, opgaaf := none }
    regimesterkte none none .anders (some true) or d = .volledig ∧
    regimesterkte none none .anders (some true) [] d = .geen ∧
    art2_154_lid4_voorstelNodig vrij vrij = false ∧
    art2_154_lid4_voorstelNodig vrij { vrij with eigenaar := .mensen 100 100 } = false ∧
    art2_154_lid4_voorstelNodig e e = false ∧ art2_154_lid4_voorstelNodig e vrij = false ∧ art2_154_lid4_voorstelNodig e moeder = true ∧
    art2_154_lid4_voorstelNodig e moeder true = false ∧ art2_154_lid4_voorstelNodig moeder moeder = false ∧
    art2_154_lid4_voorstelNodig e concern = true ∧ art2_154_lid4_voorstelNodig concern concern = false ∧
    art2_154_lid4_voorstelNodig concern familie = true ∧ art2_154_lid4_voorstelNodig familie concern = true ∧
    art2_154_lid4_voorstelNodig familie e = false ∧ art2_154_lid4_voorstelNodig e klein = false ∧
    art2_154_lid4_voorstelNodig klein { klein with op := Datum.nr ⟨2029, 1, 1⟩ } = true ∧
    art2_154_lid4_voorstelNodig { moeder with doorhaling := some (d, moeder.vrijstellingen) } familie = false := by
  decide +kernel

/-! ## Commissarissen benoemen (art. 2:158 en 2:159) -/

/-- Art. 2:158 lid 6: voor hoeveel zetels de ondernemingsraad een versterkt recht van aanbeveling heeft: een derde, waarbij het aantal leden eerst naar beneden wordt afgerond op een veelvoud van drie. -/
@[artikel "2:158" 6]
def art2_158_versterkt (leden : Nat) : Nat := leden / 3

/-- Een aanbeveling van de ondernemingsraad voor een versterkte zetel. -/
@[artikel "2:158" 6, artikel "2:158" 7]
structure VersterkteAanbeveling where
  /-- De raad van commissarissen maakt bezwaar omdat hij verwacht dat de kandidaat ongeschikt is of de raad niet naar behoren wordt samengesteld. -/
  bezwaar : Option Bezwaargrond := none
  redenenMeegedeeld : Bool := true
  /-- De dag waarop het overleg met de ondernemingsraad begon, en de dag van het verzoek aan de ondernemingskamer. -/
  overlegBegonnen : Dag
  /-- In het overleg zijn raad en ondernemingsraad het eens geworden dat deze kandidaat niet op de voordracht komt. -/
  eensOverAnder : Bool := false
  verzoek : Option Dag := none
  /-- De ondernemingskamer verklaarde het bezwaar gegrond of ongegrond; `none`: zij besliste (nog) niet. -/
  beslissing : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:158 lid 6: de raad maakt bezwaar op een van de twee gronden: de kandidaat zal ongeschikt zijn, of de raad zal
"niet naar behoren … zijn samengesteld". -/
@[artikel "2:158" 6]
def VersterkteAanbeveling.bezwaarOpGrond (a : VersterkteAanbeveling) : Bool :=
  a.bezwaar == some .ongeschikt || a.bezwaar == some .samenstelling

/-- Art. 2:158 lid 6 en 7: het verzoek aan de ondernemingskamer "het bezwaar gegrond te verklaren" kan worden behandeld: er is een bezwaar op een van de twee gronden, na mededeling van redenen en vier weken overleg, en alleen als er "geen overeenstemming kan worden bereikt".
De vier weken staan in de wet; eindigen zij in een weekend of op een feestdag, dan verlengt de Algemene termijnenwet ze. -/
@[artikel "2:158" 6, artikel "2:158" 7]
def VersterkteAanbeveling.verzoekOntvankelijk (a : VersterkteAanbeveling) : Bool :=
  a.bezwaarOpGrond && a.redenenMeegedeeld && !a.eensOverAnder &&
    a.verzoek.any fun d => (AlgemeneTermijnenwet.einddag a.overlegBegonnen (.weken 4)).any (· < d)

/-- Art. 2:158 lid 6–8: de ondernemingskamer verklaarde op verzoek een bezwaar op een van de twee gronden gegrond. "Tegen de
beslissing … staat geen rechtsmiddel open", ook niet als het verzoek te vroeg kwam. De ondernemingsraad kan dan "een
nieuwe aanbeveling doen". -/
@[artikel "2:158" 6, artikel "2:158" 7, artikel "2:158" 8]
def VersterkteAanbeveling.nieuweAanbeveling (a : VersterkteAanbeveling) : Bool :=
  a.bezwaarOpGrond && a.verzoek.isSome && a.beslissing == some true

/-- Art. 2:158 lid 6–8: de raad moet de kandidaat nu op de voordracht zetten: hij maakte geen bezwaar op een van de twee gronden, of de ondernemingskamer verklaarde dat ongegrond. Zolang er wordt overlegd of de ondernemingskamer nog niet besliste, hoeft het niet, en
ook niet als hij het met de ondernemingsraad eens werd over een ander. -/
@[artikel "2:158" 6, artikel "2:158" 7, artikel "2:158" 8]
def VersterkteAanbeveling.opVoordracht (a : VersterkteAanbeveling) : Bool :=
  !a.eensOverAnder && (!a.bezwaarOpGrond || (a.verzoek.isSome && a.beslissing == some false))

/-- Art. 2:158 lid 8: de ondernemingsraad wordt opgeroepen; daarna staat er niets meer open en er volgt geen kostenveroordeling, net als bij de coöperatie (art. 2:63f lid 10). -/
@[artikel "2:158" 8]
def art2_158_lid8_procedure (raadOpgeroepen : Bool) : Bool × Bool × Bool := art2_63f_procedure false raadOpgeroepen true

/-- **De ondernemingsraad mag bij acht commissarissen er twee aandragen, bij negen drie.** Weigeren kan de raad alleen via de ondernemingskamer, en niet voordat vier weken is gepraat. -/
theorem art2_158_versterktRecht : let d := Datum.nr ⟨2026, 9, 1⟩; let a : VersterkteAanbeveling := { overlegBegonnen := d }
    art2_158_versterkt 8 = 2 ∧ art2_158_versterkt 9 = 3 ∧ art2_158_versterkt 3 = 1 ∧ art2_158_versterkt 5 = 1 ∧ a.opVoordracht = true ∧ ({ a with bezwaar := some .ongeschikt } : VersterkteAanbeveling).opVoordracht = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29), beslissing := some true } : VersterkteAanbeveling).opVoordracht = false ∧ ({ a with bezwaar := some .samenstelling, verzoek := some (d + 29), beslissing := some true } : VersterkteAanbeveling).opVoordracht = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 28) } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29) } : VersterkteAanbeveling).verzoekOntvankelijk = true ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29), eensOverAnder := true } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧
    ({ a with verzoek := some (d + 29) } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧
    ({ a with bezwaar := some .ongeschikt } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧
    ({ a with bezwaar := some .mededelingGebrekkig, verzoek := some (d + 29) } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧
    ({ a with bezwaar := some .samenstelling, verzoek := some (d + 29) } : VersterkteAanbeveling).verzoekOntvankelijk = true ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 28), beslissing := some true } : VersterkteAanbeveling).opVoordracht = false ∧
    ({ a with bezwaar := some .ongeschikt, eensOverAnder := true } : VersterkteAanbeveling).opVoordracht = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29), beslissing := some true } : VersterkteAanbeveling).nieuweAanbeveling = true ∧
    a.nieuweAanbeveling = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29) } : VersterkteAanbeveling).opVoordracht = false ∧
    ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29), beslissing := some false } : VersterkteAanbeveling).opVoordracht = true ∧ ({ a with bezwaar := some .ongeschikt, verzoek := some (d + 29), beslissing := some false } : VersterkteAanbeveling).nieuweAanbeveling = false ∧
    ({ overlegBegonnen := Datum.nr ⟨2026, 9, 5⟩, bezwaar := some .ongeschikt, verzoek := some (Datum.nr ⟨2026, 10, 5⟩) } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧ ({ overlegBegonnen := Datum.nr ⟨2026, 9, 5⟩, bezwaar := some .ongeschikt, verzoek := some (Datum.nr ⟨2026, 10, 6⟩) } : VersterkteAanbeveling).verzoekOntvankelijk = true ∧
    ({ a with bezwaar := some .mededelingGebrekkig, verzoek := some (d + 29), beslissing := some true } : VersterkteAanbeveling).opVoordracht = true ∧
    ({ a with bezwaar := some .ongeschikt, redenenMeegedeeld := false, verzoek := some (d + 29) } : VersterkteAanbeveling).verzoekOntvankelijk = false ∧
    art2_158_lid8_procedure true = (true, false, false) ∧
    art2_158_lid8_procedure false = (false, false, false) := by decide +kernel

/-- Art. 2:158 lid 3: de profielschets is in orde: over omvang en samenstelling, en besproken met de algemene vergadering en de ondernemingsraad, ook na elke wijziging. -/
@[artikel "2:158" 3]
def art2_158_lid3_profiel (omvangEnSamenstelling besprokenMetVergadering besprokenMetRaad : Bool) : Bool := omvangEnSamenstelling && besprokenMetVergadering && besprokenMetRaad

/-- Een voordracht van de raad van commissarissen aan de algemene vergadering. -/
@[artikel "2:158" 4, artikel "2:158" 5, artikel "2:158" 9]
structure VoordrachtStructuur where
  /-- Lid 4: "met redenen omkleed". -/
  gemotiveerd : Bool := true
  /-- Lid 4: "gelijktijdig bekend aan de algemene vergadering en aan de ondernemingsraad". -/
  gelijktijdigBekend : Bool := true
  /-- Lid 11: de ondernemingsraden van de vennootschap en van haar afhankelijke maatschappijen. Anders dan bij art. 2:144a
  lid 2 maakt het niet uit waar de meeste werknemers werken. -/
  raden : Radenveld := ⟨[1], none⟩
  /-- Lid 4: de ondernemingsraad kon "tijdig voor de datum van oproeping" een standpunt bepalen. -/
  gelegenheidVoorOproeping : Bool := true
  /-- Lid 5: vergadering (of de commissie van lid 10) en ondernemingsraad wisten op tijd van de vacature, de reden, het profiel en een eventueel versterkt recht, zodat zij iemand konden aanbevelen. -/
  vacatureGemeld : Bool := true
  /-- De stemming: voor de benoeming, en tegen de voordracht. -/
  voorBenoeming : Stemming
  tegenVoordracht : Stemming
  /-- Lid 9: de stemming was in een tweede vergadering, nadat in de eerste wel de meerderheid tegen was maar geen derde van het kapitaal. -/
  tweedeVergadering : Bool := false
  /-- Lid 9: na de eerste vergadering is die tweede bijeengeroepen, maar nog niet gehouden. -/
  tweedeBijeengeroepen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:158 lid 4, 5 en 11: de voordracht mag naar de algemene vergadering en is behoorlijk voorbereid. Een gebrek maakt
de benoeming niet vanzelf ongedaan: het artikel noemt geen gevolg, dus gelden de gewone regels (art. 2:14 en 2:15).
Of het standpunt van de ondernemingsraad ook moet worden meegestuurd, zegt niet dit lid maar art. 2:144a lid 1. -/
@[artikel "2:158" 4, artikel "2:158" 5, artikel "2:158" 11]
def VoordrachtStructuur.inOrde (v : VoordrachtStructuur) : Bool :=
  v.gemotiveerd && v.gelijktijdigBekend && (v.raden.bevoegd.isEmpty || v.gelegenheidVoorOproeping) && v.vacatureGemeld

/-- Art. 2:158 lid 5: hij kan de raad van commissarissen een kandidaat aanbevelen: de algemene vergadering en de
ondernemingsraad. Anders dan bij de coöperatie (art. 2:63f lid 4) hoort het bestuur er niet bij. -/
@[artikel "2:158" 5]
def Aanbeveler.magAanbevelenNv (a : Aanbeveler) : Bool := a == .algemeneVergadering || a == .ondernemingsraad

/-- Art. 2:158 lid 4 en 2:160, en voor de bv 2:268 lid 4 en 2:270: deze persoon is als commissaris benoembaar. "Onverminderd het bepaalde in
artikel 160 kunnen de statuten de kring van benoembare personen niet beperken": onder het structuurregime telt een
statutaire eis alleen als de statuten volgens lid 12 geldig van lid 4 afwijken (`afgeweken`). `aanEisVoldaan`: hij voldoet
aan de statutaire eis, of de vergadering zette haar opzij. -/
@[artikel "2:158" 4, artikel "2:160", artikel "2:268" 4, artikel "2:270"]
def benoembaarMetRegime (structuurregime afgeweken : Bool) (band : Commissarisband) (aanEisVoldaan : Bool) : Bool :=
  (!structuurregime || band.kanCommissaris) && ((structuurregime && !afgeweken) || aanEisVoldaan)

/-- Art. 2:142 lid 1, 2:158 lid 4 en 2:160: benoembaar als commissaris van een nv. Een statutaire eis opzij zetten vraagt
de meerderheid van art. 2:142 lid 1. Voor de bv: `art2_268_benoembaar`. -/
@[artikel "2:142" 1, artikel "2:158" 4, artikel "2:160"]
def art2_158_benoembaar (structuurregime afgeweken : Bool) (band : Commissarisband) (voldoetAanStatuten : Bool)
    (terzijde : Stemming) : Bool :=
  benoembaarMetRegime structuurregime afgeweken band (voldoetAanKwaliteitseis voldoetAanStatuten terzijde)

-- Art. 2:158 lid 4, eerste zin, zondert dezelfde commissarissen uit als art. 2:63f lid 2; de toelichting is als in art. 2:107a lid 3.
attribute [artikel "2:158" 4] art2_63f_lid2_voordrachtNodig Raadsspreker.magToelichten

/-- Art. 2:158 lid 9: de voordracht is afgewezen: met een volstrekte meerderheid die ten minste een derde van het kapitaal vertegenwoordigt; in de tweede vergadering is de meerderheid genoeg. "Alsdan maakt de raad van commissarissen een nieuwe voordracht op." -/
@[artikel "2:158" 9]
def VoordrachtStructuur.afgewezen (v : VoordrachtStructuur) : Bool := v.tegenVoordracht.metDerdeKapitaal || (v.tweedeVergadering && v.tegenVoordracht.volstrekt)

/-- Art. 2:158 lid 9, tweede zin: er kan een tweede vergadering komen. -/
@[artikel "2:158" 9]
def VoordrachtStructuur.tweedeVergaderingMogelijk (v : VoordrachtStructuur) : Bool := !v.tweedeVergadering && v.tegenVoordracht.volstrekt && !v.tegenVoordracht.metDerdeKapitaal

/-- Art. 2:158 lid 4 en 9: wie de kandidaat benoemt. Benoemt de vergadering hem niet en wijst zij de voordracht ook niet af, dan doet de raad van commissarissen het zelf. `none`: niemand: de voordracht is afgewezen, of er komt nog een tweede vergadering. Leeskeuze: is die bijeengeroepen, dan wacht de raad
haar af; anders zou zij niets meer kunnen afwijzen. Andere lezing: de raad kan meteen na de eerste vergadering benoemen. -/
@[artikel "2:158" 4, artikel "2:158" 9]
def VoordrachtStructuur.benoemdDoor (v : VoordrachtStructuur) : Option BenoemerCommissaris :=
  if v.afgewezen || (v.tweedeVergaderingMogelijk && v.tweedeBijeengeroepen) then none else if v.voorBenoeming.volstrekt then some .algemeneVergadering else some .raadVanCommissarissen

/-- **Niet komen opdagen is instemmen.** Wijst de vergadering de kandidaat niet met een derde van het kapitaal af, dan benoemt de raad van commissarissen hem gewoon. Bij de coöperatie (art. 2:63f) beslist dan de ondernemingskamer. -/
theorem art2_158_stilte : let nee : Stemming := { voor := 40, uitgebracht := 50, kapitaalVoor := 40, geplaatst := 100 }; let v : VoordrachtStructuur := { voorBenoeming := { voor := 10, uitgebracht := 50 }, tegenVoordracht := { voor := 0, uitgebracht := 50 } }
    v.benoemdDoor = some .raadVanCommissarissen ∧ ({ v with voorBenoeming := { voor := 26, uitgebracht := 50 } } : VoordrachtStructuur).benoemdDoor = some .algemeneVergadering ∧ ({ v with tegenVoordracht := nee } : VoordrachtStructuur).benoemdDoor = none ∧
    ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 } } : VoordrachtStructuur).benoemdDoor = some .raadVanCommissarissen ∧ ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 } } : VoordrachtStructuur).tweedeVergaderingMogelijk = true ∧
    ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 }, tweedeVergadering := true } : VoordrachtStructuur).benoemdDoor = none ∧ ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 }, tweedeVergadering := true } : VoordrachtStructuur).tweedeVergaderingMogelijk = false ∧
    ({ v with tegenVoordracht := nee } : VoordrachtStructuur).tweedeVergaderingMogelijk = false ∧
    v.tweedeVergaderingMogelijk = false ∧
    ({ v with tegenVoordracht := { nee with kapitaalVoor := 33 }, tweedeBijeengeroepen := true } : VoordrachtStructuur).benoemdDoor = none ∧
    ({ v with tweedeBijeengeroepen := true } : VoordrachtStructuur).benoemdDoor = some .raadVanCommissarissen ∧
    (VoordrachtCooperatie.benoemdDoor { kennisgeving := 0, daartoeBijeen := some 70, verzoekBenoeming := some (71, .raadVanCommissarissen) }) = some .ondernemingskamer ∧
    raadVoltallig 2 = false ∧ art2_158_lid3_profiel true true false = false ∧ art2_158_lid3_profiel true false true = false ∧ art2_158_lid3_profiel false true true = false ∧ art2_158_lid3_profiel true true true = true := by decide +kernel

/-- **De ondernemingsraad van een dochterbedrijf praat mee over de commissarissen, ook als de meeste mensen in het
buitenland werken.** Voor het standpunt van art. 2:144a telt hij dan niet. De voordracht gaat tegelijk naar vergadering en
ondernemingsraad. Het bestuur beveelt bij een nv niemand aan, en een eis uit de statuten telt alleen als zij geldig
van lid 4 afwijken; zie ook `art2_158_statutaireEis`. -/
theorem art2_158_voorbereiding : let s : Stemming := { voor := 0, uitgebracht := 1 }; let sinds := Datum.nr ⟨2026, 7, 1⟩
    let v : VoordrachtStructuur := { voorBenoeming := s, tegenVoordracht := s }
    let dochter : Raadsstandpunt := { eigenRaad := false, raadBijDochter := true, meerderheidInNederland := false }
    v.inOrde = true ∧ ({ v with gelijktijdigBekend := false } : VoordrachtStructuur).inOrde = false ∧
    ({ v with gemotiveerd := false } : VoordrachtStructuur).inOrde = false ∧
    ({ v with vacatureGemeld := false } : VoordrachtStructuur).inOrde = false ∧
    ({ v with raden := ⟨[2], none⟩, gelegenheidVoorOproeping := false } : VoordrachtStructuur).inOrde = false ∧
    dochter.magNaarVergadering = true ∧
    ({ v with raden := ⟨[], none⟩, gelegenheidVoorOproeping := false } : VoordrachtStructuur).inOrde = true ∧
    Aanbeveler.bestuur.magAanbevelenNv = false ∧ Aanbeveler.bestuur.magAanbevelen = true ∧
    Aanbeveler.individueelLid.magAanbevelenNv = false ∧
    Aanbeveler.algemeneVergadering.magAanbevelenNv = true ∧ Aanbeveler.ondernemingsraad.magAanbevelenNv = true ∧
    art2_158_benoembaar true false .geen false s = true ∧ art2_158_benoembaar true true .geen false s = false ∧
    art2_158_benoembaar true true .geen true s = true ∧ art2_158_benoembaar false false .geen false s = false ∧
    art2_158_benoembaar true false .inDienst true s = false ∧ art2_158_benoembaar false false .inDienst true s = true ∧
    art2_63f_lid2_voordrachtNodig false (sinds - 1) sinds = false ∧ Raadsspreker.anderLid.magToelichten = false := by
  decide +kernel

/-- Art. 2:158 lid 10, 2:161 lid 2 en 2:162: de vergadering kan haar recht om aan te bevelen (of het ontslag van een commissaris te vragen, of bij een bestuurder te worden gehoord) aan een commissie van aandeelhouders overdragen, voor telkens hooguit twee jaar, en altijd terugnemen. Uitkomst: de commissie heeft het recht op deze
dag. De overdracht eindigt op dezelfde datum, zoveel jaar later; op die dag heeft de vergadering het recht zelf weer. Voor de coöperatie bestaat zo'n commissie niet: art. 2:63i lid 2 noemt alleen art. 2:63f lid 11. -/
@[artikel "2:158" 10, artikel "2:161" 2, artikel "2:162"]
def art2_158_lid10_commissie (overgedragen : Dag) (jaren : Nat) (teruggenomen : Option Dag) (op : Dag) : Bool := decide (jaren ≤ 2 ∧ overgedragen ≤ op ∧ op < Kalender.jarenLater overgedragen jaren) && teruggenomen.all (op < ·)

/-- Hoe meer ondernemingsraden hun recht gebruiken (art. 2:158 lid 11 en 2:107a lid 4). -/
@[artikel "2:158" 11, artikel "2:107a" 4]
inductive Radenrecht where
  | afzonderlijk | gezamenlijk
  deriving DecidableEq, Repr

/-- Art. 2:158 lid 11: elk apart, maar het versterkte recht van lid 6 samen. Bij het standpunt over grote besluiten (art. 2:107a lid 4) altijd samen. -/
@[artikel "2:158" 11]
def art2_158_lid11_hoe (versterkteAanbeveling : Bool) : Radenrecht := if versterkteAanbeveling then .gezamenlijk else .afzonderlijk

/-- Een lid van art. 2:158 waarvan de statuten afwijken. -/
@[artikel "2:158" 12]
def art2_158_lid12_magAfwijken (lid zin : Nat) (raadKeurtGoed ondernemingsraadStemtIn : Bool) : Bool := raadKeurtGoed && ondernemingsraadStemtIn && ([2, 4, 5, 6, 7].contains lid || (lid == 9 && decide (3 ≤ zin)))

/-- **Een diploma-eis in de statuten telt onder het structuurregime alleen als de commissarissen de afwijking vooraf
goedkeurden en de ondernemingsraad toestemde** (lid 12). Anders is ook iemand zonder diploma benoembaar. -/
theorem art2_158_statutaireEis (raad or : Bool) : let s : Stemming := { voor := 0, uitgebracht := 1 }
    art2_158_benoembaar true (art2_158_lid12_magAfwijken 4 4 raad or) .geen false s = !(raad && or) ∧
    art2_158_benoembaar true (art2_158_lid12_magAfwijken 4 4 raad or) .geen true s = true := by
  cases raad <;> cases or <;> decide

/-- **Van het recht om een kandidaat weg te stemmen kan niemand de aandeelhouders beroven**: de eerste twee zinnen van lid 9 liggen vast. Over het versterkte recht valt te praten, als commissarissen en ondernemingsraad het goed vinden. -/
theorem art2_158_afwijken : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_158_lid12_magAfwijken 9 1 true true = false ∧ art2_158_lid12_magAfwijken 9 2 true true = false ∧ art2_158_lid12_magAfwijken 9 5 true true = true ∧ art2_158_lid12_magAfwijken 6 1 true true = true ∧ art2_158_lid12_magAfwijken 6 1 true false = false ∧ art2_158_lid12_magAfwijken 6 1 false true = false ∧
    art2_158_lid12_magAfwijken 3 1 true true = false ∧ art2_158_lid12_magAfwijken 1 1 true true = false ∧ art2_158_lid12_magAfwijken 8 1 true true = false ∧ art2_158_lid12_magAfwijken 2 1 true true = true ∧ art2_158_lid12_magAfwijken 4 1 true true = true ∧ art2_158_lid12_magAfwijken 7 1 true true = true ∧
    art2_158_lid12_magAfwijken 5 1 true true = true ∧ art2_158_lid12_magAfwijken 9 3 true true = true ∧
    art2_158_lid10_commissie d 2 none (Datum.nr ⟨2028, 8, 31⟩) = true ∧
    art2_158_lid10_commissie d 2 none (Datum.nr ⟨2028, 9, 1⟩) = false ∧ art2_158_lid10_commissie d 3 none d = false ∧
    art2_158_lid10_commissie d 2 (some (d + 5)) (d + 5) = false ∧ art2_158_lid10_commissie d 2 (some (d + 5)) (d + 4) = true ∧ art2_158_lid10_commissie d 2 none (d - 1) = false ∧ art2_158_lid11_hoe true = .gezamenlijk ∧ art2_158_lid11_hoe false = .afzonderlijk := by decide +kernel

/-- Art. 2:158 lid 4, 2:159 lid 1 en 2:161a lid 3: wie benoemt, en of dat op voordracht van de raad gebeurt. De algemene vergadering benoemt op voordracht (tot art. 2:158 lid 9 anders zegt), en zonder voordracht als alle commissarissen ontbreken. Ontbreken zij na een opzegging van het vertrouwen, dan
stelt de ondernemingskamer tijdelijk commissarissen aan. -/
@[artikel "2:158" 4, artikel "2:159" 1, artikel "2:161a" 3]
def art2_159_benoemer (commissarissen : Nat) (naOpzeggingVertrouwen : Bool) : BenoemerCommissaris × Bool :=
  if 0 < commissarissen then (.algemeneVergadering, true)
  else (if naOpzeggingVertrouwen then .ondernemingskamer else .algemeneVergadering, false)

/-- Art. 2:159 lid 2: wie de vergadering bijeenroept, vertelt de ondernemingsraad op tijd dat er commissarissen worden benoemd, en voor welke plaatsen zijn versterkte recht geldt. -/
@[artikel "2:159" 2]
def art2_159_lid2_ingelicht (tijdig versterkteZetelsVermeld : Bool) : Bool := tijdig && versterkteZetelsVermeld

/-- Art. 2:159 lid 3: ook als de vergadering benoemt, geldt het versterkte recht van de ondernemingsraad (art. 2:158 lid 6–8, 10 en 11). Uitkomst: het aantal zetels daarvoor. -/
@[artikel "2:159" 3]
def art2_159_lid3_versterkt (nieuweRaad : Nat) : Nat := art2_158_versterkt nieuweRaad

-- Art. 2:159 lid 3 verklaart ook lid 7, 8, 10 en 11 van art. 2:158 van overeenkomstige toepassing.
attribute [artikel "2:159" 3] VersterkteAanbeveling.verzoekOntvankelijk VersterkteAanbeveling.opVoordracht
  VersterkteAanbeveling.nieuweAanbeveling art2_158_lid8_procedure art2_158_lid10_commissie art2_158_lid11_hoe

/-- **Verdwijnt de hele raad door een vliegtuigongeluk, dan kiest de vergadering zelf; stuurt zij hem weg, dan kiest de rechter.** Zitten er nog commissarissen, dan benoemt de vergadering wie zij voordragen. -/
theorem art2_159_weg : art2_159_benoemer 0 false = (.algemeneVergadering, false) ∧ art2_159_benoemer 0 true = (.ondernemingskamer, false) ∧ art2_159_benoemer 2 false = (.algemeneVergadering, true) ∧ art2_159_benoemer 1 true = (.algemeneVergadering, true) ∧ art2_159_lid3_versterkt 3 = 1 ∧
    art2_159_lid2_ingelicht true false = false ∧ art2_159_lid2_ingelicht false true = false ∧ art2_159_lid2_ingelicht true true = true := by decide

/-- Art. 2:160a: de beloningscommissie van de raad is goed samengesteld: er zit iemand in die de ondernemingsraad met zijn versterkte recht aanbeval. Alleen nodig als de raad de beloning van bestuurders vaststelt en zo'n commissie heeft. -/
@[artikel "2:160a"]
def art2_160a_commissie (raadBepaaltBeloning commissieIngesteld lidMetVersterkteAanbeveling : Bool) : Bool := !(raadBepaaltBeloning && commissieIngesteld) || lidMetVersterkteAanbeveling

/-- **Praten de commissarissen in een clubje over het loon van de directie, dan zit de man of vrouw van de ondernemingsraad erbij.** -/
theorem art2_160a_clubje (l : Bool) : art2_160a_commissie true true false = false ∧ art2_160a_commissie true true true = true ∧ art2_160a_commissie true false l = true ∧ art2_160a_commissie false true l = true := by cases l <;> decide

/-! ## Het vertrouwen opzeggen (art. 2:161a) -/

/-- Een besluit om het vertrouwen in de hele raad van commissarissen op te zeggen. -/
@[artikel "2:161a" 1, artikel "2:161a" 2]
structure Wantrouwensbesluit where
  stemming : Stemming
  gemotiveerd : Bool := true
  /-- Er is een ondernemingsraad. In de uitloop van art. 2:154 lid 2 kan het regime gelden zonder dat er nog een is; dan
  valt er niemand in te lichten. -/
  heeftOndernemingsraad : Bool := true
  /-- De dag waarop het bestuur de ondernemingsraad over voorstel en gronden inlichtte, en die van de vergadering. -/
  raadIngelicht : Option Dag
  vergadering : Dag
  /-- Een standpunt van de ondernemingsraad is doorgegeven aan (de raad van commissarissen, de algemene vergadering); `none`: er is geen standpunt. -/
  standpuntDoorgegeven : Option (Bool × Bool) := none
  /-- Wie een voorgeschreven mededeling miste, bekrachtigde het besluit (art. 2:14 lid 2): de ondernemingsraad, of de raad van commissarissen. -/
  bekrachtigdDoorOndernemingsraad : Bool := false
  bekrachtigdDoorCommissarissen : Bool := false
  /-- De commissarissen zijn na een eerdere opzegging door de ondernemingskamer aangesteld. -/
  aangesteldDoorOndernemingskamer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:161a lid 1–3: het besluit is genomen en alle commissarissen zijn direct ontslagen. De tijdige kennisgeving aan de ondernemingsraad, en die van zijn standpunt aan de raad van commissarissen, zijn voorgeschreven mededelingen aan een ander dan de
vergadering: zonder is het besluit nietig, tenzij die ander het bekrachtigt (art. 2:14 lid 2). Ontbreken de redenen, of hoorde de vergadering zelf het standpunt niet, dan werkt het ontslag tot de rechter het besluit vernietigt (`vernietigbaar`). -/
@[artikel "2:161a" 1, artikel "2:161a" 2, artikel "2:161a" 3]
def Wantrouwensbesluit.ontslaatRaad (w : Wantrouwensbesluit) : Bool :=
  w.stemming.metDerdeKapitaal && !w.aangesteldDoorOndernemingskamer &&
    (!w.heeftOndernemingsraad || w.raadIngelicht.any (fun d => decide (d + 30 ≤ w.vergadering)) || w.bekrachtigdDoorOndernemingsraad) && (w.standpuntDoorgegeven.all (·.1) || w.bekrachtigdDoorCommissarissen)

/-- Art. 2:161a lid 1 en 2: het genomen besluit is vernietigbaar: het is niet "met redenen omkleed", of de vergadering hoorde het standpunt van de ondernemingsraad niet. Lezing: dat zijn gebreken in de totstandkoming (art. 2:15 lid 1 onder a). -/
@[artikel "2:161a" 1, artikel "2:161a" 2]
def Wantrouwensbesluit.vernietigbaar (w : Wantrouwensbesluit) : Bool := w.ontslaatRaad && (!w.gemotiveerd || w.standpuntDoorgegeven.any (!·.2))

/-- Wat er na het ontslag moet gebeuren (art. 2:161a lid 3 en 4). -/
@[artikel "2:161a" 3, artikel "2:161a" 4]
inductive NaWantrouwen where
  /-- Het bestuur vraagt de ondernemingskamer onverwijld tijdelijke commissarissen. -/
  | verzoekOndernemingskamer
  /-- De tijdelijke raad zorgt binnen de gestelde termijn voor een nieuwe raad volgens art. 2:158. -/
  | nieuweRaadBevorderen
  | klaar
  deriving DecidableEq, Repr

/-- Art. 2:161a lid 3 en 4: de volgende stap. -/
@[artikel "2:161a" 3, artikel "2:161a" 4]
def volgendeStapNaWantrouwen (tijdelijkeRaad nieuweRaad : Bool) : NaWantrouwen := if nieuweRaad then .klaar else if tijdelijkeRaad then .nieuweRaadBevorderen else .verzoekOndernemingskamer

/-- **Aandeelhouders van een structuurvennootschap kunnen één commissaris niet ontslaan, maar wel allemaal tegelijk.** De ondernemingsraad moet dat dertig dagen van tevoren weten. Tijdelijke commissarissen van de rechter kunnen zij niet wegsturen. In de bedenktijd kan het ook niet (art.
2:114b). -/
theorem art2_161a_allemaal : let v := Datum.nr ⟨2026, 9, 30⟩; let w : Wantrouwensbesluit := { stemming := { voor := 60, uitgebracht := 100, kapitaalVoor := 34, geplaatst := 100 }, raadIngelicht := some (v - 30), vergadering := v }
    w.ontslaatRaad = true ∧ ({ w with raadIngelicht := some (v - 29) } : Wantrouwensbesluit).ontslaatRaad = false ∧
    ({ w with raadIngelicht := none } : Wantrouwensbesluit).ontslaatRaad = false ∧
    ({ w with raadIngelicht := none, heeftOndernemingsraad := false } : Wantrouwensbesluit).ontslaatRaad = true ∧
    ({ w with stemming := { w.stemming with kapitaalVoor := 33 } } : Wantrouwensbesluit).ontslaatRaad = false ∧
    ({ w with gemotiveerd := false } : Wantrouwensbesluit).ontslaatRaad = true ∧ ({ w with gemotiveerd := false } : Wantrouwensbesluit).vernietigbaar = true ∧ ({ w with standpuntDoorgegeven := some (true, false) } : Wantrouwensbesluit).vernietigbaar = true ∧ ({ w with standpuntDoorgegeven := some (false, true) } : Wantrouwensbesluit).ontslaatRaad = false ∧
    ({ w with standpuntDoorgegeven := some (true, true) } : Wantrouwensbesluit).vernietigbaar = false ∧ ({ w with standpuntDoorgegeven := some (true, true) } : Wantrouwensbesluit).ontslaatRaad = true ∧ w.vernietigbaar = false ∧ ({ w with raadIngelicht := some (v - 29), bekrachtigdDoorOndernemingsraad := true } : Wantrouwensbesluit).ontslaatRaad = true ∧
    ({ w with standpuntDoorgegeven := some (false, true), bekrachtigdDoorOndernemingsraad := true } : Wantrouwensbesluit).ontslaatRaad = false ∧ ({ w with standpuntDoorgegeven := some (false, true), bekrachtigdDoorCommissarissen := true } : Wantrouwensbesluit).ontslaatRaad = true ∧
    ({ w with aangesteldDoorOndernemingskamer := true } : Wantrouwensbesluit).ontslaatRaad = false ∧ art2_144_mag .algemeneVergadering .algemeneVergadering true = false ∧ Vergaderbevoegdheid.vertrouwenOpzeggen.opgeschort true false = true ∧
    volgendeStapNaWantrouwen false false = .verzoekOndernemingskamer ∧ volgendeStapNaWantrouwen true false = .nieuweRaadBevorderen ∧ volgendeStapNaWantrouwen true true = .klaar := by decide +kernel

/-! ## Het bestuur benoemen, en één bestuur (art. 2:162 en 2:164a) -/

/-- Art. 2:162 en 2:164a lid 2: de raad van commissarissen, of bij één bestuur de niet uitvoerende bestuurders, benoemt of ontslaat een (uitvoerende) bestuurder. De vergadering hoort van een benoeming vooraf, en wordt over een ontslag gehoord; zonder die voorgeschreven mededeling is het besluit nietig (art. 2:14 lid 2), tot de vergadering het bekrachtigt (`bekrachtigd`); de commissie van art. 2:158 lid 10 kan daarvoor in haar plaats komen. De bevoegdheid "kan niet door enige bindende voordracht worden beperkt": staat er toch een in de statuten (`_bindendeVoordracht`), dan
verandert zij niets. -/
@[artikel "2:162", artikel "2:164a" 2]
def art2_162_geldig (s : Regimesterkte) (ontslag vergaderingIngelicht vergaderingGehoord _bindendeVoordracht : Bool) (bekrachtigd : Bool := false) : Bool :=
  s == .volledig && (bekrachtigd || if ontslag then vergaderingGehoord else vergaderingIngelicht)

/-- Art. 2:164a lid 2: de niet uitvoerende bestuurders benoemen deze bestuurder: alleen "de uitvoerende bestuurders", en
alleen onder het volledige regime. De niet uitvoerende bestuurders worden benoemd zoals commissarissen (lid 1). -/
@[artikel "2:164a" 1, artikel "2:164a" 2]
def art2_164a_doorNietUitvoerenden (s : Regimesterkte) (takenVerdeeld uitvoerend : Bool) : Bool :=
  s == .volledig && takenVerdeeld && uitvoerend

/-- Art. 2:164a lid 1, tweede zin: deze bepaling over de raad of een commissaris geldt ook voor de niet uitvoerende
bestuurders: "artikel 158 leden 2 tot en met 12, 159, 160, 161 en 161a". Art. 2:160a staat er niet bij. -/
@[artikel "2:164a" 1]
def art2_164a_lid1_vanToepassing (artikelnummer : String) (lid : Nat) : Bool :=
  (artikelnummer == "158" && decide (2 ≤ lid ∧ lid ≤ 12)) || ["159", "160", "161", "161a"].contains artikelnummer

-- Art. 2:164a lid 4, tweede zin, luidt als art. 2:164 lid 2.
attribute [artikel "2:164a" 4] zonderGoedkeuring

/-- **Bij één bestuur kiezen de toezichthouders alleen de uitvoerende bestuurders, niet elkaar.** Keuren zij een groot besluit
niet goed, dan is de nv toch gebonden. De beloningscommissie van art. 2:160a geldt voor hen niet. -/
theorem art2_164a_eenBestuur : art2_164a_doorNietUitvoerenden .volledig true true = true ∧
    art2_164a_doorNietUitvoerenden .volledig true false = false ∧
    art2_164a_doorNietUitvoerenden .volledig false true = false ∧
    art2_164a_doorNietUitvoerenden .verzwakt true true = false ∧
    art2_164a_lid1_vanToepassing "158" 1 = false ∧ art2_164a_lid1_vanToepassing "158" 2 = true ∧
    art2_164a_lid1_vanToepassing "158" 12 = true ∧ art2_164a_lid1_vanToepassing "158" 13 = false ∧
    ["159", "160", "161", "161a"].all (art2_164a_lid1_vanToepassing · 1) = true ∧
    art2_164a_lid1_vanToepassing "160a" 1 = false ∧ art2_164a_lid1_vanToepassing "162" 1 = false ∧
    zonderGoedkeuring true (goedkeuringNietUitvoerenden true false 2 4) true = (false, true) := by decide

/-- Art. 2:158 lid 1 en 2:164a lid 1: de structuurvennootschap heeft het vereiste toezicht: een raad van commissarissen, of niet uitvoerende bestuurders, in beide gevallen ten minste drie. Voor hen gelden art. 2:158–2:161a. `afgeweken`: de statuten
noemen volgens art. 2:158 lid 12 (`art2_158_lid12_magAfwijken`) een ander minimum; een raad zonder leden is er nooit. -/
@[artikel "2:158" 1, artikel "2:164a" 1]
def art2_164a_toezicht (commissarissen : Option Nat) (nietUitvoerend : Option Nat) (afgeweken : Option Nat := none) : Bool :=
  let genoeg (n : Nat) : Bool := match afgeweken with
    | some m => decide (max 1 m ≤ n)
    | none => raadVoltallig n
  commissarissen.any genoeg || nietUitvoerend.any genoeg

/-- **Onder het volledige regime kiezen de commissarissen de directie, onder het verzwakte de aandeelhouders.** Ontslaan kan de raad pas na een gesprek met de vergadering. Een nv kan voor één bestuur kiezen, een coöperatie nu nog niet (art. 2:63k). -/
theorem art2_162_directie : art2_162_geldig .volledig false true false false = true ∧ art2_162_geldig .volledig false false false false = false ∧ art2_162_geldig .volledig false false false false true = true ∧ art2_162_geldig .volledig true false false false true = true ∧ art2_162_geldig .verzwakt true false true false true = false ∧ art2_162_geldig .volledig false true false true = true ∧ art2_162_geldig .volledig true true false false = false ∧ art2_162_geldig .volledig true false true false = true ∧
    art2_162_geldig .verzwakt false true true false = false ∧ art2_162_geldig .geen false true true false = false ∧ art2_164a_toezicht none (some 3) = true ∧ art2_164a_toezicht none (some 2) = false ∧ art2_164a_toezicht (some 3) none = true ∧ art2_164a_toezicht none none = false ∧ art2_164a_toezicht (some 2) none (some 2) = true ∧ art2_164a_toezicht (some 1) none (some 2) = false ∧ art2_164a_toezicht (some 0) none (some 0) = false ∧ art2_164a_toezicht (some 1) none (some 1) = true ∧ art2_164a_toezicht (some 3) none (some 4) = false ∧
    art2_63k_lid1_zonderRaad peildatum true = false := by decide

/-! ## Grenzen -/

/-- **Een bezwaar waarover de ondernemingskamer niet besliste, houdt de kandidaat van de voordracht, maar geeft de ondernemingsraad ook nog geen nieuwe aanbeveling.** Een familieregeling kan al op de sterfdag worden gesloten, en een commissie begint op de dag van de overdracht. -/
theorem art2_158_zonderVerzoek : let d := Datum.nr ⟨2026, 9, 1⟩
    ({ overlegBegonnen := d, bezwaar := some .ongeschikt } : VersterkteAanbeveling).opVoordracht = false ∧ ({ overlegBegonnen := d, bezwaar := some .ongeschikt } : VersterkteAanbeveling).nieuweAanbeveling = false ∧ (Familielid.bloedverwant ⟨0, 1⟩ d (some d)).gelijkgesteld = true ∧ art2_158_lid10_commissie d 2 none d = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
