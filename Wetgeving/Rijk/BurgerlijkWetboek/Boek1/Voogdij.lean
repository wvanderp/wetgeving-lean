import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind

/-!
# Burgerlijk Wetboek Boek 1, titel 14: voogdij (art. 1:280–1:336a)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De dag waarop een beschikking over voogdij werkt, rekent `gezagsingang` in `OuderlijkGezag.lean` uit; de gronden voor beëindiging (art. 1:327) staan in
`CurateleEnGezag.lean`, de naamswijziging van art. 1:282 lid 7 in `GezagKoppelingen.lean`. Het bewind van de voogd staat in `VoogdijBewind.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie voogd kan zijn (art. 1:302–1:304) -/

/-- Wie voogd kan worden over een kind. -/
@[artikel "1:302" 1, artikel "1:302" 2]
inductive Voogdsoort where
  | natuurlijkPersoon
  | gecertificeerdeInstelling
  /-- De "daartoe door Onze Minister van Justitie aanvaarde rechtspersoon". -/
  | aanvaardeRechtspersoon
  deriving DecidableEq, Repr

/-- Art. 1:302 lid 1 en 2: aan welke soort de rechter de voogdij kan opdragen: van de rechtspersonen een gecertificeerde instelling, maar voor een kind van lid 2 (`Asielkind.onderLid6`: het asielverzoek loopt en het is "in verband daarmee" hier, of het hoort tot een aangewezen categorie) uitsluitend de aanvaarde
rechtspersoon. Een natuurlijk persoon komt bij elk kind in aanmerking; of deze persoon het kan, zegt `Voogdkandidaat.kan`. -/
@[artikel "1:302" 1, artikel "1:302" 2]
def Voogdsoort.benoembaar (v : Voogdsoort) (asielkindOfAangewezen : Bool) : Bool := match v with
  | .natuurlijkPersoon => true
  | .gecertificeerdeInstelling => !asielkindOfAangewezen
  | .aanvaardeRechtspersoon => asielkindOfAangewezen

/-- Waardoor iemand de voogdij kwijtraakte (art. 1:335). -/
@[artikel "1:335"]
inductive Voogdijverlies where
  /-- Een natuurlijk persoon, op grond van art. 1:327 onder a, b of c. -/
  | beeindiging327
  /-- Een rechtspersoon, op grond van art. 1:328. -/
  | beeindiging328
  | ontslag
  deriving DecidableEq, Repr

/-- Art. 1:335: kan hij opnieuw voogd over dit kind worden? Niet na een beëindiging op grond van art. 1:327. ("Artikel 327, eerste lid": art. 1:327 heeft geen leden.) Een instelling die de voogdij op grond van art. 1:328 verloor, noemt het artikel niet. -/
@[artikel "1:335"]
def art1_335_herbenoembaar (v : Voogdijverlies) : Bool := v != .beeindiging327

/-- Iemand die tot voogd kan worden benoemd. -/
@[artikel "1:302" 1, artikel "1:302" 2, artikel "1:302" 3]
structure Voogdkandidaat where
  soort : Voogdsoort := .natuurlijkPersoon
  /-- Een natuurlijk persoon is volgens art. 1:246 onbevoegd (`art1_246_onbevoegd`). -/
  onbevoegd : Bool := false
  /-- De aanvaarding door de minister, met voorwaarden en voor bepaalde tijd (lid 3). -/
  aanvaarding : Option AanvaardeRechtspersoon := none
  /-- Hij had al eens de voogdij over dit kind en raakte die zo kwijt (art. 1:335). -/
  eerderVerlies : Option Voogdijverlies := none
  deriving DecidableEq, Repr

/-- Art. 1:246, 1:302 lid 1 tot en met 3 en 1:335: kan deze kandidaat op deze dag voogd worden over dit kind? -/
@[artikel "1:302" 1, artikel "1:302" 2, artikel "1:302" 3, artikel "1:335"]
def Voogdkandidaat.kan (k : Voogdkandidaat) (kind : Asielkind) (op : Dag) : Bool := k.soort.benoembaar kind.onderLid6 && k.eerderVerlies.all art1_335_herbenoembaar && match k.soort with
  | .natuurlijkPersoon => !k.onbevoegd
  | .gecertificeerdeInstelling => true
  | .aanvaardeRechtspersoon => k.aanvaarding.any (·.bevoegd op)

/-- **Voor elk kind is er precies één soort rechtspersoon die voogd kan worden**: bij een kind van art. 1:302 lid 2 de aanvaarde, anders de gecertificeerde instelling. -/
theorem art1_302_eenSoort (a : Bool) : Voogdsoort.gecertificeerdeInstelling.benoembaar a ≠ Voogdsoort.aanvaardeRechtspersoon.benoembaar a := by cases a <;> decide

/-- **Een oom kan ook voogd worden over een asielkind, een zus van zeventien niet.** De aanvaarde rechtspersoon kan het alleen zolang zijn aanvaarding loopt, en een kind dat hier niet om de aanvraag is, valt niet onder lid 2. -/
theorem art1_302_oom (op : Dag) : let asielkind : Asielkind := { aanvraag := true, verblijftDaarom := true }; let r : Voogdkandidaat := { soort := .aanvaardeRechtspersoon, aanvaarding := some { aanvaardDoorMinister := true, tot := some 100 } }
    ({} : Voogdkandidaat).kan asielkind op = true ∧ ({ onbevoegd := art1_246_onbevoegd ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩ } : Voogdkandidaat).kan {} op = false ∧ r.kan asielkind 100 = true ∧ r.kan asielkind 101 = false ∧ r.kan {} 100 = false ∧
    { r with aanvaarding := none }.kan asielkind 100 = false ∧ ({ soort := .gecertificeerdeInstelling } : Voogdkandidaat).kan asielkind op = false ∧ ({ soort := .gecertificeerdeInstelling } : Voogdkandidaat).kan { asielkind with verblijftDaarom := false } op = true := by
  refine ⟨rfl, ?_, by decide, by decide, by decide, by decide, rfl, rfl⟩
  have h : art1_246_onbevoegd ⟨2006, 2, 10⟩ ⟨2024, 2, 9⟩ = true := by decide +kernel
  simp [Voogdkandidaat.kan, h]

/-- Art. 1:302 lid 4: welke artikelen voor de aanvaarde rechtspersoon overeenkomstig gelden. Art. 1:305 is vervallen. -/
@[artikel "1:302" 4]
def art1_302_lid4_vanToepassing (artikelnummer : Nat) : Bool := [303, 304, 305, 328].contains artikelnummer

/-- Is deze voogd een rechtspersoon waarvoor dit artikel geldt? Voor de aanvaarde rechtspersoon alleen als art. 1:302 lid 4 het noemt. -/
@[artikel "1:302" 4]
def Voogdsoort.valtOnder (s : Voogdsoort) (artikelnummer : Nat) : Bool := match s with
  | .natuurlijkPersoon => false
  | .gecertificeerdeInstelling => true
  | .aanvaardeRechtspersoon => art1_302_lid4_vanToepassing artikelnummer

/-- Art. 1:306a: geldt dit artikel van de zesde afdeling (art. 1:280 tot en met 1:377) voor deze voogdij? Niet voor voorlopige voogdij (art. 1:241, 1:268 en 1:331). -/
@[artikel "1:306a"]
def art1_306a_vanToepassing (voorlopig : Bool) : Bool := !voorlopig

/-- Art. 1:303 (en 1:302 lid 4): heeft deze voogd een bevoegdheid of verplichting die een gewone voogd heeft of niet heeft (`gewoneVoogd`)? Een instelling "dezelfde", "voor zover de wet niet anders bepaalt" (`wetAnders`: wat de wet voor haar bepaalt). `none`: bij voorlopige voogdij van een
instelling geldt dit artikel niet (art. 1:306a). -/
@[artikel "1:303", artikel "1:302" 4, artikel "1:306a"]
def art1_303_heeft (s : Voogdsoort) (gewoneVoogd : Bool) (wetAnders : Option Bool := none) (voorlopig : Bool := false) : Option Bool :=
  if !s.valtOnder 303 then some gewoneVoogd else if art1_306a_vanToepassing voorlopig then some (wetAnders.getD gewoneVoogd) else none

/-- Art. 1:304 (en 1:302 lid 4): waarvoor een bestuurder volgens dit artikel naast de instelling "hoofdelijk en persoonlijk" aansprakelijk is: "iedere schade, die te wijten is aan een niet-behoorlijke uitoefening van de voogdij", tenzij hij bewijst dat hij daaraan geen schuld heeft. Niet bij voorlopige voogdij (art. 1:306a). -/
@[artikel "1:302" 4, artikel "1:304" 1, artikel "1:304" 2, artikel "1:306a"]
def art1_304_bestuurderAansprakelijk (s : Voogdsoort) (schadeDoorSlechteVoogdij : Nat) (bewijstGeenSchuld : Bool) (voorlopig : Bool := false) : Nat := if s.valtOnder 304 && art1_306a_vanToepassing voorlopig && !bewijstGeenSchuld then schadeDoorSlechteVoogdij else 0

/-- Art. 1:306 lid 1: mag deze voogd het kind daar plaatsen? "Zonder toestemming van de rechtbank" mag een gecertificeerde instelling het "niet buiten Nederland plaatsen"; voor de aanvaarde rechtspersoon noemt art. 1:302 lid 4 het artikel niet, en voor voorlopige voogdij geldt het niet (art. 1:306a). -/
@[artikel "1:306" 1, artikel "1:306a"]
def art1_306_magPlaatsen (s : Voogdsoort) (buitenNederland toestemmingRechtbank : Bool) (voorlopig : Bool := false) : Bool := !(buitenNederland && s.valtOnder 306 && art1_306a_vanToepassing voorlopig) || toestemmingRechtbank

/-- Art. 1:306 lid 2: geeft de rechter die toestemming? "Slechts, indien hij de plaatsing voor de minderjarige wenselijk acht." -/
@[artikel "1:306" 2]
def art1_306_buitenlandPlaatsing (wenselijk : Bool) : Bool := Gezagstoets.alleenIndienWenselijk.toewijzen { wenselijk, verzet := false, vreesVerwaarlozing := false }

/-- **Een instelling heeft als voogd dezelfde plichten als een oom, en haar bestuurders staan er zelf voor in**, maar een kind in het buitenland plaatsen kan zij niet zonder de rechtbank. De bestuurder die bewijst dat hem niets te verwijten valt, gaat vrijuit. -/
theorem art1_303_instelling (s : Voogdsoort) (g b w : Bool) (n : Nat) : art1_303_heeft s g = some g ∧ art1_303_heeft .gecertificeerdeInstelling true (some false) = some false ∧ art1_303_heeft .aanvaardeRechtspersoon true (some false) = some false ∧ art1_303_heeft .natuurlijkPersoon g (some b) = some g ∧ art1_304_bestuurderAansprakelijk .gecertificeerdeInstelling n false = n ∧
    art1_304_bestuurderAansprakelijk .aanvaardeRechtspersoon n false = n ∧ art1_304_bestuurderAansprakelijk .natuurlijkPersoon n b = 0 ∧ art1_304_bestuurderAansprakelijk s n true = 0 ∧ art1_306_magPlaatsen .gecertificeerdeInstelling true (art1_306_buitenlandPlaatsing w) = w ∧
    art1_306_magPlaatsen .gecertificeerdeInstelling false b = true ∧ art1_306_magPlaatsen .aanvaardeRechtspersoon true b = true ∧ art1_306_magPlaatsen .natuurlijkPersoon true b = true := by
  refine ⟨by cases s <;> cases g <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp [art1_304_bestuurderAansprakelijk], by cases w <;> rfl, by cases b <;> rfl, by cases b <;> rfl, by cases b <;> rfl⟩

/-! ## Begin en einde (art. 1:280–1:283) -/

/-- Wie opdracht geeft om de benoeming door een ouder aan de voogd te betekenen (art. 1:280 onder a). -/
@[artikel "1:280"]
inductive Betekeningsopdracht where
  | belanghebbende
  | raad
  | iemandAnders
  deriving DecidableEq, Repr

/-- Art. 1:280 onder a, laatste zin: "iedere belanghebbende, alsmede de raad voor de kinderbescherming". -/
@[artikel "1:280"]
def Betekeningsopdracht.kan (b : Betekeningsopdracht) : Bool := b != .iemandAnders

/-- Art. 1:280 onder a: een door een ouder benoemde voogd verklaart zich bereid binnen veertien dagen na de betekening, of binnen twee maanden als hij buiten Nederland is. -/
@[artikel "1:280"]
def art1_280_bereidverklaringTot (betekend : Dag) (buitenNederland : Bool) : Option Dag :=
  AlgemeneTermijnenwet.einddag betekend (if buitenNederland then .maanden 2 else .dagen 14)

/-- De verklaring van een door een ouder benoemde voogd dat hij de voogdij aanvaardt. -/
@[artikel "1:280"]
structure Voogdbereidverklaring where
  op : Dag
  /-- "In persoon of bij bijzondere gevolmachtigde." -/
  persoonlijkOfBijzondereVolmacht : Bool := true
  /-- "Ter griffie van de rechtbank" die in zaken over minderjarigen bevoegd is. -/
  juisteGriffie : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:280 onder a: de dag waarop de voogdij van de door een ouder benoemde voogd begint: die van zijn verklaring "na het overlijden van deze ouder"; `none`: zij begint zo niet. `betekend`: de dag en van wie de opdracht kwam; zonder betekening, of in opdracht van wie dat niet kon vragen, loopt er geen termijn. `aanwijzingWerkt`: `art1_293_werkt`. -/
@[artikel "1:280", artikel "1:293"]
def art1_280_begint (overleden : Dag) (betekend : Option (Dag × Betekeningsopdracht)) (buitenNederland aanwijzingWerkt : Bool) (v : Voogdbereidverklaring) : Option Dag :=
  if aanwijzingWerkt && v.persoonlijkOfBijzondereVolmacht && v.juisteGriffie && decide (overleden ≤ v.op) && betekend.all (fun (b, o) => !o.kan || (art1_280_bereidverklaringTot b buitenNederland).any fun e => decide (v.op ≤ e)) then some v.op else none

/-- **Wie bij leven van de ouder al ja zei, moet dat na het overlijden nog eens doen, en op tijd.** Zolang de benoeming niet is betekend, kan het altijd nog. -/
theorem art1_280_overlijden : let overleden := Datum.nr ⟨2024, 1, 10⟩; let betekend := (Datum.nr ⟨2024, 1, 26⟩, Betekeningsopdracht.raad); let v (d : Datum) : Voogdbereidverklaring := { op := d.nr }
    art1_280_begint overleden (some betekend) false true (v ⟨2023, 6, 1⟩) = none ∧ art1_280_begint overleden (some betekend) false true (v ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 2, 9⟩) ∧ art1_280_begint overleden (some betekend) false true (v ⟨2024, 2, 10⟩) = none ∧ art1_280_begint overleden (some (betekend.1, .iemandAnders)) false true (v ⟨2024, 2, 10⟩) = some (Datum.nr ⟨2024, 2, 10⟩) ∧
    art1_280_begint overleden (some betekend) true true (v ⟨2024, 3, 26⟩) = some (Datum.nr ⟨2024, 3, 26⟩) ∧ art1_280_begint overleden (some betekend) true true (v ⟨2024, 3, 27⟩) = none ∧ art1_280_begint overleden none false true (v ⟨2024, 6, 1⟩) = some (Datum.nr ⟨2024, 6, 1⟩) ∧
    art1_280_begint overleden none false false (v ⟨2024, 6, 1⟩) = none ∧ art1_280_begint overleden none false true (v ⟨2024, 1, 10⟩) = some overleden ∧ art1_280_begint overleden none false true (v ⟨2024, 1, 9⟩) = none ∧ art1_280_begint overleden none false true { v ⟨2024, 6, 1⟩ with persoonlijkOfBijzondereVolmacht := false } = none ∧
    art1_280_begint overleden none false true { v ⟨2024, 6, 1⟩ with juisteGriffie := false } = none ∧ [Betekeningsopdracht.belanghebbende, .raad, .iemandAnders].map (·.kan) = [true, true, false] := by decide +kernel

/-- Hoe een voogd zich tegenover de rechter bereid verklaart (art. 1:280 onder b). -/
@[artikel "1:280"]
inductive Bereidheidswijze where
  /-- `benoemendeRechter`: "ten overstaan van de rechter die benoemt". -/
  | mondeling (benoemendeRechter : Bool)
  /-- `griffieVanBenoeming`: "ter griffie waar de benoeming zal geschieden". -/
  | schriftelijk (griffieVanBenoeming : Bool)
  deriving DecidableEq, Repr

@[artikel "1:280"]
def Bereidheidswijze.geldig : Bereidheidswijze → Bool
  | .mondeling juist | .schriftelijk juist => juist

/-- Art. 1:280 onder b: de dag waarop de voogdij van een door de rechter benoemde voogd begint: als de beslissing onherroepelijk is of, bij voorraad, daags na verstrekking of verzending. Hij moet zich voor de benoeming bereid hebben verklaard; anders `none`. -/
@[artikel "1:280"]
def art1_280_benoemdVanaf (bereid : Option (Dag × Bereidheidswijze)) (benoemd gewijsde : Dag) (voorraadVerzonden : Option Dag) : Option Dag :=
  if bereid.any fun (d, w) => decide (d ≤ benoemd) && w.geldig then some (gezagsingang gewijsde voorraadVerzonden) else none

/-- **De rechter kan niemand tegen zijn wil voogd maken**: zonder voorafgaande bereidverklaring begint de voogdij niet. -/
theorem art1_280_bereid (b g : Dag) (v : Option Dag) (w : Bereidheidswijze) : art1_280_benoemdVanaf none b g v = none ∧ art1_280_benoemdVanaf (some (10, .schriftelijk true)) 20 50 none = some 50 ∧ art1_280_benoemdVanaf (some (10, .mondeling true)) 20 50 (some 22) = some 23 ∧
    art1_280_benoemdVanaf (some (21, w)) 20 50 v = none ∧ art1_280_benoemdVanaf (some (20, .mondeling true)) 20 50 none = some 50 ∧ art1_280_benoemdVanaf (some (10, .schriftelijk false)) 20 50 v = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een beschikking die de voogdij van deze voogd raakt (art. 1:281 lid 1). -/
@[artikel "1:281" 1]
inductive Voogdijeinde where
  /-- Onder a. -/
  | ontslag
  | beeindiging
  /-- Onder b: het gezag gaat naar een of beide ouders. -/
  | gezagAanOuders
  /-- Onder c: naar een andere voogd volgens art. 1:299a. -/
  | andereVoogd299a
  /-- Een schorsing (art. 1:298 of 1:331); die beëindigt de voogdij niet. -/
  | schorsing
  deriving DecidableEq, Repr

/-- Art. 1:281: de dag waarop de voogdij eindigt: als de beschikking onherroepelijk is of, bij voorraad, daags na verstrekking of verzending. `none`: zij eindigt niet. -/
@[artikel "1:281" 1, artikel "1:281" 2]
def Voogdijeinde.dag (e : Voogdijeinde) (gewijsde : Dag) (voorraadVerzonden : Option Dag) : Option Dag := if e == .schorsing then none else some (gezagsingang gewijsde voorraadVerzonden)

/-- **Een geschorste voogd blijft voogd; een ontslagen voogd is het niet meer zodra het ontslag vaststaat.** -/
theorem art1_281_geschorst (g v : Dag) (w : Option Dag) (e : Voogdijeinde) (h : e ≠ .schorsing) : Voogdijeinde.schorsing.dag g w = none ∧ e.dag g none = some g ∧ e.dag g (some v) = some (v + 1) := by
  refine ⟨rfl, ?_, ?_⟩ <;> cases e <;> simp_all [Voogdijeinde.dag, gezagsingang]

/-- Een verzoek om samen voogd te zijn. -/
@[artikel "1:282" 1, artikel "1:282" 4]
structure SamenVoogd where
  /-- "Op eensluidend verzoek van de voogd en een ander": beiden vragen hetzelfde, en een van hen is al voogd. -/
  eensluidendVerzoek : Bool
  eenIsVoogd : Bool
  /-- De ander staat "in een nauwe persoonlijke betrekking tot het kind". -/
  nauweBetrekking : Bool
  /-- De ander is niet volgens art. 1:246 onbevoegd. -/
  anderBevoegd : Bool := true
  /-- Tijdelijke voogdij naar art. 1:296 of 1:297. -/
  tijdelijk : Bool := false
  /-- Een van beiden is een rechtspersoon. -/
  rechtspersoon : Bool := false
  weging : Belangenweging
  deriving DecidableEq, Repr

/-- Art. 1:282 lid 1, 3 en 4: gezamenlijke voogdij, tenzij gegronde vrees voor verwaarlozing; niet bij tijdelijke voogdij en niet met een rechtspersoon. -/
@[artikel "1:282" 1, artikel "1:282" 3, artikel "1:282" 4]
def SamenVoogd.toewijsbaar (s : SamenVoogd) : Bool :=
  s.eensluidendVerzoek && s.eenIsVoogd && s.nauweBetrekking && !s.tijdelijk && !s.rechtspersoon && Gezagsverzoek.gezamenlijkeVoogdij.toewijzen s.anderBevoegd s.weging

/-- **Twee mensen die geen van beiden voogd zijn, kunnen zo niet samen voogd worden.** Is een van hen dat al, dan is alleen vrees voor verwaarlozing een reden om te weigeren. -/
theorem art1_282_eenIsVoogd (b : Belangenweging) (s : SamenVoogd) : let v : SamenVoogd := { eensluidendVerzoek := true, eenIsVoogd := true, nauweBetrekking := true, weging := b }
    v.toewijsbaar = !b.vreesVerwaarlozing ∧ { s with eenIsVoogd := false }.toewijsbaar = false ∧ { s with eensluidendVerzoek := false }.toewijsbaar = false ∧ { s with nauweBetrekking := false }.toewijsbaar = false ∧ { s with rechtspersoon := true }.toewijsbaar = false ∧
    { s with tijdelijk := true }.toewijsbaar = false ∧ { s with anderBevoegd := false }.toewijsbaar = false := by
  simp [SamenVoogd.toewijsbaar, Gezagsverzoek.toewijzen, Gezagsverzoek.toets, Gezagstoets.toewijzen]

/-- Art. 1:282 lid 2: wie als voogd worden aangemerkt: "voor de duur van de gezamenlijke uitoefening" beiden. -/
@[artikel "1:282" 2]
def art1_282_voogden (voogd ander : String) (gezamenlijk : Bool) : List String := if gezamenlijk then [voogd, ander] else [voogd]

/-- Art. 1:282 lid 5 met 1:253a lid 1: aan wie voogden een geschil over de gezamenlijke uitoefening kunnen voorleggen. Lid 5 noemt art. 1:253i niet, dat bij ouders geschillen over het bewind naar de kantonrechter stuurt; dus altijd de rechtbank. De andere leden
van art. 1:253a staan voor voogden in `GezagKoppelingen.lean`. -/
@[artikel "1:282" 5]
def art1_282_geschil (gezamenlijk doorVoogd : Bool) : Option Geschilrechter := ({ gezamenlijkGezag := gezamenlijk, doorOuder := doorVoogd } : Gezagsgeschil).rechter

/-- Hoeveel iemand voor het kind moet doen dat onder zijn voogdij staat. -/
@[artikel "1:282" 6, artikel "1:336"]
inductive Verzorgingsplicht where
  /-- Art. 1:336: ervoor zorgen dat het kind "overeenkomstig diens vermogen wordt verzorgd en opgevoed". -/
  | latenVerzorgen
  /-- Art. 1:282 lid 6: de plicht en het recht om het zelf te verzorgen en op te voeden. -/
  | zelfVerzorgen
  deriving DecidableEq, Repr

/-- Art. 1:282 lid 6 en 1:336: wie alleen voogd is, zorgt dát het kind wordt verzorgd; twee voogden samen moeten en mogen het zelf doen. -/
@[artikel "1:282" 6, artikel "1:336"]
def voogdVerzorgingsplicht (gezamenlijk : Bool) : Verzorgingsplicht := if gezamenlijk then .zelfVerzorgen else .latenVerzorgen

/-- Art. 1:282 lid 6: samen zijn zij ook onderhoudsplichtig (art. 1:253w) zolang de voogdij duurt, behalve als pleegouders met een pleegcontract. -/
@[artikel "1:282" 6]
def art1_282_onderhoudsplichtig (gezamenlijk pleegcontract : Bool) : Bool := gezamenlijk && !pleegcontract

/-- **Een voogd alleen betaalt niets voor het kind, twee voogden samen wel.** Wie een partner medevoogd laat worden, haalt een onderhoudsplicht in huis. Pleegouders met een pleegcontract niet, maar ook zij verzorgen het kind zelf. -/
theorem art1_282_dubbelIsDuurder (p : Bool) (a b : String) : art1_282_onderhoudsplichtig false p = false ∧ art1_282_onderhoudsplichtig true false = true ∧ art1_282_onderhoudsplichtig true true = false ∧ voogdVerzorgingsplicht true = .zelfVerzorgen ∧ voogdVerzorgingsplicht false = .latenVerzorgen ∧
    art1_282_voogden a b true = [a, b] ∧ art1_282_voogden a b false = [a] := by simp [art1_282_onderhoudsplichtig, voogdVerzorgingsplicht, art1_282_voogden]

/-- **Ruzie over het spaargeld van het kind gaat bij twee voogden naar de rechtbank, bij ouders naar de kantonrechter.** -/
theorem art1_282_spaargeld (d : Bool) : art1_282_geschil true true = some .rechtbank ∧ ({ overBewind := true } : Gezagsgeschil).rechter = some .kantonrechter ∧ art1_282_geschil false d = none ∧ art1_282_geschil true false = none := by cases d <;> decide

/-- Waardoor de gezamenlijke voogdij ophoudt. -/
@[artikel "1:282a" 1, artikel "1:282b", artikel "1:323", artikel "1:334" 3]
inductive Samenvoogdijeinde where
  /-- Een van beiden overlijdt. -/
  | overlijden
  /-- Art. 1:323: op verzoek van een voogd of van beiden. -/
  | opVerzoek
  /-- De rechtbank beëindigt de voogdij van een van hen. -/
  | beeindigingVanEen
  /-- De voogdij van beiden is door ontslag of beëindiging voorbij (art. 1:281 lid 1 onder a). -/
  | beiden
  /-- Art. 1:281 lid 1 onder b. -/
  | gezagAanOuders
  /-- Art. 1:281 lid 1 onder c. -/
  | andereVoogd299a
  deriving DecidableEq, Repr

/-- Wie daarna het gezag heeft. -/
@[artikel "1:281" 1, artikel "1:282b", artikel "1:323", artikel "1:334" 1, artikel "1:334" 3]
inductive NaGezamenlijkeVoogdij where
  /-- De andere voogd, zonder dat de rechter hoeft te kiezen. -/
  | anderVanRechtswege
  /-- De rechter bepaalt wie van beiden, per kind. -/
  | rechterKiestEenVanBeiden
  /-- Geen van beiden; de rechter voorziet in het gezag. -/
  | rechterVoorziet
  | ouders
  /-- De nieuwe voogd van art. 1:299a. -/
  | nieuweVoogd
  deriving DecidableEq, Repr

/-- Art. 1:281 lid 1, 1:282b, 1:323 en 1:334: wie na de gezamenlijke voogdij het gezag heeft. -/
@[artikel "1:281" 1, artikel "1:282b", artikel "1:323", artikel "1:334" 1, artikel "1:334" 3]
def naGezamenlijkeVoogdij : Samenvoogdijeinde → NaGezamenlijkeVoogdij
  | .overlijden | .beeindigingVanEen => .anderVanRechtswege
  | .opVerzoek => .rechterKiestEenVanBeiden
  | .beiden => .rechterVoorziet
  | .gezagAanOuders => .ouders
  | .andereVoogd299a => .nieuweVoogd

/-- Van wie een verzoek om de gezamenlijke voogdij te beëindigen uitgaat (art. 1:323). -/
@[artikel "1:323"]
inductive Verzoeker323 where
  | voogdenSamen
  | eenVoogd
  /-- Ook de rechter zelf: ambtshalve kan het niet. -/
  | iemandAnders
  deriving DecidableEq, Repr

/-- Art. 1:323: aan wie de rechter het gezag over dit kind alleen geeft: "over ieder der minderjarige kinderen" beslist hij apart (`bijEerste`: de kinderen die naar de eerste voogd gaan). `none`: hij beëindigt de gezamenlijke voogdij niet. -/
@[artikel "1:323"]
def art1_323_gezagOver (door : Verzoeker323) (eerste tweede : String) (bijEerste : List String) (kind : String) : Option String := if door == .iemandAnders then none else some (if bijEerste.contains kind then eerste else tweede)

/-- Waardoor de gezamenlijke voogdij eindigt (art. 1:282a lid 1). -/
@[artikel "1:282a" 1]
inductive EindeSamenVoogd where
  | overlijden (op : Dag)
  /-- De beschikking die de gezamenlijke uitoefening of de voogdij beëindigt; `voorraadVerzonden`: de dag van verstrekking of verzending als zij uitvoerbaar bij voorraad is. -/
  | beschikking (gewijsde : Dag) (voorraadVerzonden : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 1:282a: de dag waarop de gezamenlijke voogdij eindigt. Lid 2 volgt sinds 1 juli 2025 dezelfde regel als elke andere beslissing over gezag (`gezagsingang`). -/
@[artikel "1:282a" 1, artikel "1:282a" 2]
def EindeSamenVoogd.dag : EindeSamenVoogd → Dag
  | .overlijden op => op
  | .beschikking gewijsde voorraad => gezagsingang gewijsde voorraad

/-- **Hoger beroep houdt een samen gevoerde voogdij niet in stand als de beschikking uitvoerbaar bij voorraad is.** Zij eindigt dan de dag na verzending, hoe lang het beroep ook duurt; anders pas als de beschikking vaststaat. -/
theorem art1_282a_lid2_beroep (gewijsde verzonden : Dag) :
    (EindeSamenVoogd.beschikking gewijsde (some verzonden)).dag = verzonden + 1 ∧ (EindeSamenVoogd.beschikking gewijsde none).dag = gewijsde := by
  simp [EindeSamenVoogd.dag, gezagsingang]

/-- Art. 1:283: kan deze voogd zijn verzoek "zonder advocaat" indienen en wordt het "kosteloos" behandeld? Alleen een gecertificeerde instelling of aanvaarde rechtspersoon, en alleen een verzoek "in verband met de uitoefening van de voogdij"; niet bij voorlopige voogdij (art. 1:306a). -/
@[artikel "1:283", artikel "1:306a"]
def art1_283_zonderAdvocaatEnKosteloos (verzoeker : Voogdsoort) (verbandMetVoogdij : Bool) (voorlopig : Bool := false) : Bool := verzoeker != .natuurlijkPersoon && verbandMetVoogdij && art1_306a_vanToepassing voorlopig

/-- Art. 1:283, tweede zin: krijgt hij grossen, afschriften en uittreksels "vrij van alle kosten"? Alleen als hij ze voor zo'n verzoek vraagt. -/
@[artikel "1:283"]
def art1_283_stukkenKosteloos (verzoeker : Voogdsoort) (verbandMetVoogdij voorDitDoel : Bool) (voorlopig : Bool := false) : Bool := art1_283_zonderAdvocaatEnKosteloos verzoeker verbandMetVoogdij voorlopig && voorDitDoel

/-- **Een instelling procedeert gratis over het kind, niet over de huur van haar kantoor.** Een gewone voogd heeft een advocaat nodig. -/
theorem art1_283_huur (v : Voogdsoort) (b : Bool) : art1_283_zonderAdvocaatEnKosteloos .gecertificeerdeInstelling true = true ∧ art1_283_zonderAdvocaatEnKosteloos .aanvaardeRechtspersoon true = true ∧ art1_283_zonderAdvocaatEnKosteloos v false = false ∧
    art1_283_zonderAdvocaatEnKosteloos .natuurlijkPersoon b = false ∧ art1_283_stukkenKosteloos .gecertificeerdeInstelling true b = b ∧ art1_283_stukkenKosteloos v false b = false := by cases v <;> cases b <;> decide

vereist Jeugdwet art "5.2" voor art1_282_onderhoudsplichtig omdat "art. 1:282 lid 6: het pleegcontract"
vereist WetboekVanBurgerlijkeRechtsvordering art "265" voor Voogdbereidverklaring omdat "art. 1:280 onder a: de rechtbank in zaken over minderjarigen"

/-! ## Aanwijzing door een ouder (art. 1:292 en 1:293) -/

/-- Iemand die een ouder als voogd aanwijst. -/
@[artikel "1:292" 1, artikel "1:292" 2]
structure Aangewezene where
  naam : String
  rechtspersoon : Bool := false
  deriving DecidableEq, Repr

/-- Een aanwijzing van een voogd voor na de dood, in een testament of in het gezagsregister. -/
@[artikel "1:292" 1, artikel "1:292" 2, artikel "1:292" 4]
structure Voogdaanwijzing where
  op : Dag
  aangewezenen : List Aangewezene
  deriving DecidableEq, Repr

/-- Art. 1:292 lid 1 en 2: wie de ouder als voogd kan aanwijzen. Een rechtspersoon kan hij niet aanwijzen, dus die telt niet mee; wie twee keer is genoemd, telt een keer. Gekozen lezing: noemt hij een persoon en een rechtspersoon samen, dan blijft de aanwijzing van de persoon over. Andere lezing: dan geldt de hele aanwijzing niet, want hij wilde die persoon niet alleen. -/
@[artikel "1:292" 1, artikel "1:292" 2]
def Voogdaanwijzing.personen (v : Voogdaanwijzing) : List String := ((v.aangewezenen.filter (!·.rechtspersoon)).map (·.naam)).eraseDups

/-- Art. 1:292 lid 1 en 2: een of twee personen. -/
@[artikel "1:292" 1, artikel "1:292" 2]
def Voogdaanwijzing.geldig (v : Voogdaanwijzing) : Bool := v.personen.length == 1 || v.personen.length == 2

/-- Art. 1:292 lid 4: bij verschillende voogden in testament en register telt "de laatst gedane aanwijzing". Een aanwijzing die de ouder niet kon doen, is er geen en verdringt de andere niet. Bij dezelfde dag, waarvoor de wet niets zegt, telt hier het testament. -/
@[artikel "1:292" 4]
def art1_292_geldende (testament register : Option Voogdaanwijzing) : Option Voogdaanwijzing := match testament.filter (·.geldig), register.filter (·.geldig) with
  | some t, some r => some (if r.op ≤ t.op then t else r)
  | some t, none => some t
  | none, r => r

/-- **Wijst een moeder in haar testament Jan aan en daarna in het register een stichting, dan wordt Jan voogd.** Noemt zij later Piet, dan Piet; en noemt zij in een adem Jan en een stichting, dan alleen Jan. -/
theorem art1_292_stichting : let jan : Aangewezene := { naam := "Jan" }; let stichting : Aangewezene := { naam := "Stichting", rechtspersoon := true }; let testament : Voogdaanwijzing := { op := 10, aangewezenen := [jan] }; let piet : Voogdaanwijzing := { op := 20, aangewezenen := [{ naam := "Piet" }] }
    art1_292_geldende (some testament) (some { op := 20, aangewezenen := [stichting] }) = some testament ∧ art1_292_geldende (some testament) (some piet) = some piet ∧ art1_292_geldende (some { piet with op := 30 }) (some testament) = some { piet with op := 30 } ∧
    ({ op := 10, aangewezenen := [jan, stichting] } : Voogdaanwijzing).personen = ["Jan"] ∧ ({ op := 10, aangewezenen := [jan, jan] } : Voogdaanwijzing).personen = ["Jan"] ∧ ({ op := 10, aangewezenen := [jan, { naam := "Piet" }, { naam := "Klaas" }] } : Voogdaanwijzing).geldig = false ∧
    ({ op := 10, aangewezenen := [jan, { naam := "Piet" }] } : Voogdaanwijzing).geldig = true ∧ ({ op := 10, aangewezenen := [stichting] } : Voogdaanwijzing).geldig = false ∧ art1_292_geldende none none = none ∧ art1_292_geldende (some testament) (some { piet with op := 10 }) = some testament := by decide

/-- Art. 1:293: heeft de aanwijzing voor dit kind gevolg? Niet als de andere ouder na het overlijden het gezag heeft (van rechtswege of door de rechter), "indien en voor zover" de overledene zelf geen gezag had, of als zijn partner van rechtswege voogd wordt (art. 1:253x). Het gezag kan per kind
verschillen, dus geldt de uitkomst per kind. -/
@[artikel "1:293"]
def art1_293_werkt (andereOuderHeeftGezag overledeneHadGezag partnerWordtVoogd : Bool) : Bool := !andereOuderHeeftGezag && overledeneHadGezag && !partnerWordtVoogd

/-- **Zolang de andere ouder gezag heeft, kan een ouder in zijn testament niet over de opvoeding beschikken.** Heeft die geen gezag, dan wordt de aangewezene voogd, maar kan die ouder hem een jaar lang verdringen zonder nieuwe omstandigheden, tenzij het belang van het kind zich verzet
(art. 1:253h lid 3). -/
theorem art1_293_testamentZwak (o p : Bool) (v w : Dag) (b : Belangenweging) (h : b.verzet = false) : art1_293_werkt true o p = false ∧ naOverlijden true false = .ouderHoudtGezag ∧ art1_293_werkt false true false = true ∧ art1_293_werkt o false p = false ∧ art1_293_werkt o p true = false ∧
    (w ≤ Kalender.jarenLater v 1 → art1_253h_alsnog .overlevendeOuder true true v w b false false = true) ∧ (Kalender.jarenLater v 1 < w → art1_253h_alsnog .overlevendeOuder true true v w b false false = false) := by
  refine ⟨by simp [art1_293_werkt], by decide, rfl, by simp [art1_293_werkt], by simp [art1_293_werkt], fun k => ?_, fun k => ?_⟩
  · simp [art1_253h_alsnog, Gezagsverzoek.toets, Gezagstoets.toewijzen, h, k]
  · simp [art1_253h_alsnog, wijzigingsgrond, Nat.not_le.mpr k]

/-- Van wie de aanwijzing telt als beide ouders er een deden en allebei zijn overleden. -/
@[artikel "1:292" 3]
inductive Oudersaanwijzing where
  | vanEerste
  | vanTweede
  /-- "Dan bepaalt de rechtbank ambtshalve wiens beschikking of aantekening gevolg heeft." -/
  | rechtbankBepaalt
  | geen
  deriving DecidableEq, Repr

/-- Een ouder die een voogd aanwees en overleed. -/
@[artikel "1:292" 3, artikel "1:293"]
structure AanwijzendeOuder where
  /-- Bij zijn eigen overlijden had hij het gezag (art. 1:293 onder b). -/
  hadGezag : Bool
  /-- Wie met hem het gezag had, werd na zijn dood van rechtswege voogd (onder c). -/
  partnerWerdVoogd : Bool := false
  deriving DecidableEq, Repr

/-- Weet men wie het eerst overleed? -/
@[artikel "1:292" 3]
inductive Sterfvolgorde where
  /-- De eerste ouder stierf eerst; `tweedeKreegGezag`: de tweede had daarna op enig moment het gezag, van rechtswege of door een beschikking (art. 1:293 onder a), ook als hij het later weer verloor. -/
  | bekend (tweedeKreegGezag : Bool)
  | onbekend
  deriving DecidableEq, Repr

/-- Art. 1:292 lid 3 en 1:293: beide ouders wezen een voogd aan. Van wie telt de aanwijzing? Een aanwijzing die volgens art. 1:293 geen gevolg heeft, telt in geen enkele volgorde. Zijn er dan nog twee en is niet te weten wie het eerst stierf, dan bepaalt de rechtbank het. -/
@[artikel "1:292" 3, artikel "1:293"]
def art1_292_lid3_wiens (eerste tweede : AanwijzendeOuder) (volgorde : Sterfvolgorde) : Oudersaanwijzing :=
  let tweedeHadGezagNaEerste := match volgorde with
    | .bekend kreeg => kreeg || tweede.hadGezag
    | .onbekend => false
  match art1_293_werkt tweedeHadGezagNaEerste eerste.hadGezag eerste.partnerWerdVoogd, art1_293_werkt false tweede.hadGezag tweede.partnerWerdVoogd with
  | true, true => .rechtbankBepaalt
  | true, false => .vanEerste
  | false, true => .vanTweede
  | false, false => .geen

/-- **Na een ongeluk waarbij niemand de volgorde weet, kiest de rechtbank alleen als beide ouders gezag hadden**; had alleen de moeder het, dan telt haar aanwijzing. Kreeg de vader na haar dood het gezag, dan is de hare vervallen, ook als hij het weer verloor, en die van een ouder wiens partner voogd werd ook. -/
theorem art1_292_lid3_volgorde (k p : Bool) : let met : AanwijzendeOuder := { hadGezag := true }; let zonder : AanwijzendeOuder := { hadGezag := false }
    art1_292_lid3_wiens met met .onbekend = .rechtbankBepaalt ∧ art1_292_lid3_wiens met zonder .onbekend = .vanEerste ∧ art1_292_lid3_wiens zonder met .onbekend = .vanTweede ∧ art1_292_lid3_wiens zonder zonder .onbekend = .geen ∧
    art1_292_lid3_wiens met zonder (.bekend false) = .vanEerste ∧ art1_292_lid3_wiens met zonder (.bekend true) = .geen ∧ art1_292_lid3_wiens met met (.bekend k) = .vanTweede ∧ art1_292_lid3_wiens { met with partnerWerdVoogd := true } zonder (.bekend k) = .geen ∧
    art1_292_lid3_wiens met { met with partnerWerdVoogd := true } .onbekend = .vanEerste ∧ art1_292_lid3_wiens { hadGezag := false, partnerWerdVoogd := p } zonder (.bekend k) = .geen := by cases k <;> cases p <;> decide

/-! ## Benoeming door de rechter (art. 1:295–1:301 en 1:306a) -/

/-- Waarom de rechtbank een voogd benoemt. -/
@[artikel "1:295", artikel "1:296" 1, artikel "1:297" 1]
inductive Benoemingsgrond where
  /-- Art. 1:295: geen ouderlijk gezag en geen voogd. -/
  | geenGezag
  /-- Art. 1:296: in afwachting van het begin van de voogdij. -/
  | wachtenOpVoogd
  /-- Art. 1:297 lid 1 onder a. -/
  | tijdelijkOnmogelijk
  /-- Onder b: zijn bestaan of verblijfplaats is onbekend. -/
  | onbekendeVerblijfplaats
  /-- Onder c. -/
  | inGebreke
  deriving DecidableEq, Repr

/-- Hoe het met de voogdij over een minderjarige staat. -/
@[artikel "1:295", artikel "1:296" 1, artikel "1:297" 1, artikel "1:297" 4]
structure Voogdijsituatie where
  onderOuderlijkGezag : Bool := false
  /-- Er is "op wettige wijze" in de voogdij voorzien. -/
  inVoogdijVoorzien : Bool := true
  /-- Er is een voogd aangewezen of benoemd, maar zijn voogdij moet volgens art. 1:280 nog beginnen. Dan is er een tijdelijke voogd voor de tussentijd, geen blijvende, ook als `inVoogdijVoorzien` nog `false` is. -/
  moetNogBeginnen : Bool := false
  /-- Art. 1:297 lid 1 onder a, b en c. -/
  onmogelijk : Bool := false
  onbekend : Bool := false
  inGebreke : Bool := false
  /-- "Voorziening is nodig." -/
  voorzieningNodig : Bool := true
  /-- Art. 1:297 lid 4: het raakt maar een van twee voogden, dus de ander gaat alleen door. -/
  medevoogdGaatDoor : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:295, 1:296 lid 1 en 1:297 lid 1 en 4: op welke gronden de rechtbank een voogd benoemt; een lege lijst: niet. -/
@[artikel "1:295", artikel "1:296" 1, artikel "1:297" 1, artikel "1:297" 4]
def Voogdijsituatie.gronden (s : Voogdijsituatie) : List Benoemingsgrond :=
  if s.onderOuderlijkGezag then [] else if !s.inVoogdijVoorzien && !s.moetNogBeginnen then [.geenGezag] else if !s.voorzieningNodig then [] else
    (if s.moetNogBeginnen then [.wachtenOpVoogd] else []) ++ if s.medevoogdGaatDoor then [] else
      (if s.onmogelijk then [.tijdelijkOnmogelijk] else []) ++ (if s.onbekend then [.onbekendeVerblijfplaats] else []) ++ if s.inGebreke then [.inGebreke] else []

/-- Art. 1:296 en 1:297: is de benoemde maar een tijdelijke voogd? -/
@[artikel "1:296" 1, artikel "1:297" 1]
def Benoemingsgrond.tijdelijk : Benoemingsgrond → Bool
  | .geenGezag => false
  | _ => true

/-- Art. 1:298: is deze voogd geschorst? Zolang er een tijdelijke voogd is, "de voogd die het betreft" (`betreft`). -/
@[artikel "1:298"]
def art1_298_geschorst (tijdelijkeBenoeming : Option Benoemingsgrond) (betreft voogd : String) : Bool := tijdelijkeBenoeming.any (·.tijdelijk) && voogd == betreft

/-- **Is een voogd zoek, dan komt er een tijdelijke voogd en is hij zolang geschorst; heeft hij een medevoogd, dan gaat die alleen door.** Een kind zonder ouderlijk gezag en zonder voogd krijgt er altijd een. -/
theorem art1_295_wanneer (s : Voogdijsituatie) : ({ onbekend := true } : Voogdijsituatie).gronden = [.onbekendeVerblijfplaats] ∧ ({ onbekend := true, medevoogdGaatDoor := true } : Voogdijsituatie).gronden = [] ∧ ({ onbekend := true, voorzieningNodig := false } : Voogdijsituatie).gronden = [] ∧
    ({ inVoogdijVoorzien := false, voorzieningNodig := false } : Voogdijsituatie).gronden = [.geenGezag] ∧ { s with onderOuderlijkGezag := true }.gronden = [] ∧ ({ moetNogBeginnen := true } : Voogdijsituatie).gronden = [.wachtenOpVoogd] ∧ ({ moetNogBeginnen := true, inVoogdijVoorzien := false } : Voogdijsituatie).gronden = [.wachtenOpVoogd] ∧
    ({ onmogelijk := true, inGebreke := true } : Voogdijsituatie).gronden = [.tijdelijkOnmogelijk, .inGebreke] ∧ ({} : Voogdijsituatie).gronden = [] ∧ art1_298_geschorst (some .onbekendeVerblijfplaats) "Anna" "Anna" = true ∧ art1_298_geschorst (some .onbekendeVerblijfplaats) "Anna" "Bram" = false ∧
    art1_298_geschorst (some .geenGezag) "Anna" "Anna" = false ∧ art1_298_geschorst none "Anna" "Anna" = false := by
  refine ⟨by decide, by decide, by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Art. 1:297 lid 4 en 1:324 lid 3 en 4: gaat de andere voogd alleen door? Als er gezamenlijke voogdij is en maar een van beiden uitvalt. Valt de reden weg, dan "herleeft de gezamenlijke voogdij" vanzelf. -/
@[artikel "1:297" 4, artikel "1:324" 3, artikel "1:324" 4]
def art1_297_lid4_anderAlleen (gezamenlijk eersteValtUit tweedeValtUit : Bool) : Bool := gezamenlijk && (eersteValtUit != tweedeValtUit)

/-- Art. 1:297 lid 2 en 4: is de voogd aansprakelijk voor zijn vervanging? Als hij in gebreke is; niet als zijn medevoogd alleen doorgaat (`art1_297_lid4_anderAlleen`). -/
@[artikel "1:297" 2, artikel "1:297" 4]
def Benoemingsgrond.voogdAansprakelijk (g : Benoemingsgrond) (medevoogdGaatDoor : Bool) : Bool := g == .inGebreke && !medevoogdGaatDoor

/-- Art. 1:297 lid 2: wat de in gebreke gebleven voogd aan het kind vergoedt: de kosten van de vervanging en de schade door de verrichtingen van de benoemde voogd. Die schade kan hij op de benoemde voogd verhalen (tweede getal). -/
@[artikel "1:297" 2]
def Benoemingsgrond.vergoeding (g : Benoemingsgrond) (medevoogdGaatDoor : Bool) (kostenVervanging schadeDoorBenoemde : Nat) : Nat × Nat :=
  if g.voogdAansprakelijk medevoogdGaatDoor then (kostenVervanging + schadeDoorBenoemde, schadeDoorBenoemde) else (0, 0)

/-- Art. 1:297 lid 2 en 4: de beloning van de benoemde voogd: wat de rechtbank toekent, wat alleen in hetzelfde geval kan. -/
@[artikel "1:297" 2, artikel "1:297" 4]
def Benoemingsgrond.beloning (g : Benoemingsgrond) (medevoogdGaatDoor : Bool) (toegekend : Nat) : Nat := if g == .inGebreke && !medevoogdGaatDoor then toegekend else 0

/-- **Een voogd die ziek of zoek is, betaalt niet voor zijn vervanger; een voogd die het laat afweten wel**, tenzij zijn medevoogd het overneemt (lid 4). Laten beide voogden het afweten, dan zijn zij allebei aansprakelijk. Alleen wie voor een voogd in gebreke invalt, kan daarvoor worden beloond. -/
theorem art1_297_lid2_alleenInGebreke (g : Benoemingsgrond) (door : Bool) (k s : Nat) : (g.voogdAansprakelijk door = true ↔ g = .inGebreke ∧ door = false) ∧ Benoemingsgrond.inGebreke.vergoeding (art1_297_lid4_anderAlleen true true true) k s = (k + s, s) ∧
    Benoemingsgrond.inGebreke.vergoeding (art1_297_lid4_anderAlleen true true false) k s = (0, 0) ∧ Benoemingsgrond.inGebreke.vergoeding (art1_297_lid4_anderAlleen false true false) k s = (k + s, s) ∧ art1_297_lid4_anderAlleen true false false = false ∧
    Benoemingsgrond.inGebreke.beloning false k = k ∧ g.beloning true k = 0 ∧ Benoemingsgrond.tijdelijkOnmogelijk.beloning false k = 0 ∧ Benoemingsgrond.onbekendeVerblijfplaats.beloning false k = 0 := by
  refine ⟨by cases g <;> cases door <;> decide, rfl, rfl, rfl, rfl, rfl, by simp [Benoemingsgrond.beloning], rfl, rfl⟩

/-- Wie vraagt om de tijdelijke voogd te ontslaan (art. 1:296 lid 2 en 1:297 lid 3). -/
@[artikel "1:296" 2, artikel "1:297" 3]
inductive Vervangingsontslagverzoeker where
  | tijdelijkeVoogdZelf
  | vervangenVoogd
  | iemandAnders
  deriving DecidableEq, Repr

/-- Kan deze persoon het vragen? Bij art. 1:296 alleen "hem die hij vervangt", bij art. 1:297 ook de tijdelijke voogd zelf. -/
@[artikel "1:296" 2, artikel "1:297" 3]
def Vervangingsontslagverzoeker.kan (v : Vervangingsontslagverzoeker) : Benoemingsgrond → Bool
  | .geenGezag => false
  | .wachtenOpVoogd => v == .vervangenVoogd
  | _ => v != .iemandAnders

/-- Art. 1:296 lid 2 en 1:297 lid 3: is de reden weg, wordt de tijdelijke voogd dan op verzoek ontslagen? Bij art. 1:296 altijd; bij art. 1:297 niet als de rechtbank "dit niet in het belang van het kind noodzakelijk oordeelt". Dat is hier letterlijk gelezen: alleen ontslag als het voor het kind noodzakelijk is, dus ook niet
als zijn belang neutraal is. Andere lezing: ontslag, tenzij het belang van het kind zich ertegen verzet. -/
@[artikel "1:296" 2, artikel "1:297" 3]
def Benoemingsgrond.ontslagTijdelijke (g : Benoemingsgrond) (redenVervallen : Bool) (verzoeker : Vervangingsontslagverzoeker) (noodzakelijkVoorKind : Bool) : Bool :=
  redenVervallen && verzoeker.kan g && (g == .wachtenOpVoogd || noodzakelijkVoorKind)

/-- **De invaller voor een voogd die nog moet beginnen, kan zelf geen ontslag vragen; de invaller voor een zieke voogd wel.** -/
theorem art1_296_lid2_wie (g : Benoemingsgrond) (v : Vervangingsontslagverzoeker) (n : Bool) : Benoemingsgrond.wachtenOpVoogd.ontslagTijdelijke true .tijdelijkeVoogdZelf n = false ∧ Benoemingsgrond.wachtenOpVoogd.ontslagTijdelijke true .vervangenVoogd n = true ∧
    Benoemingsgrond.tijdelijkOnmogelijk.ontslagTijdelijke true .tijdelijkeVoogdZelf true = true ∧ Benoemingsgrond.tijdelijkOnmogelijk.ontslagTijdelijke true .vervangenVoogd false = false ∧ g.ontslagTijdelijke false v n = false ∧ g.ontslagTijdelijke true .iemandAnders n = false ∧
    Benoemingsgrond.geenGezag.ontslagTijdelijke true v n = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by cases g <;> rfl, rfl⟩

/-- Wie om een voogd of om ontslag van een voogd vraagt. -/
@[artikel "1:299", artikel "1:324" 2]
inductive Voogdijverzoeker where
  | bloedOfAanverwant
  | raad
  | schuldeiser
  | andereBelanghebbende
  /-- De voogd zelf. Art. 1:324 lid 2 noemt hem apart; bij art. 1:299 is hij een van de "andere belanghebbenden", bijvoorbeeld als hij tijdelijk niet kan. -/
  | voogdZelf
  | ambtshalve
  | geenBelanghebbende
  deriving DecidableEq, Repr

/-- Art. 1:299: kan de rechtbank zo een voogd benoemen? "Behoudens artikel 282a": eindigde de gezamenlijke voogdij en heeft een van beiden daarna het gezag alleen (`anderHeeftGezag`), dan is er geen benoeming. -/
@[artikel "1:299"]
def Voogdijverzoeker.kanBenoeming (v : Voogdijverzoeker) (anderHeeftGezag : Bool) : Bool := v != .geenBelanghebbende && !anderHeeftGezag

/-- Art. 1:324 lid 2: kan de rechtbank zo een onbevoegde voogd ontslaan? -/
@[artikel "1:324" 2]
def Voogdijverzoeker.kanOntslagOnbevoegde (v : Voogdijverzoeker) : Bool := v != .geenBelanghebbende

/-- **Een schuldeiser kan om een voogd vragen, en ook om het ontslag van een voogd die onder curatele staat.** Een voogd die naar het ziekenhuis moet, kan zelf om een tijdelijke voogd vragen, en de rechtbank kan het ook uit zichzelf. -/
theorem art1_299_schuldeiser (v : Voogdijverzoeker) : Voogdijverzoeker.schuldeiser.kanBenoeming false = true ∧ Voogdijverzoeker.schuldeiser.kanOntslagOnbevoegde = true ∧ Voogdijverzoeker.ambtshalve.kanBenoeming false = true ∧ v.kanBenoeming true = false ∧ Voogdijverzoeker.voogdZelf.kanBenoeming false = true ∧ Voogdijverzoeker.geenBelanghebbende.kanBenoeming false = false ∧
    Voogdijverzoeker.voogdZelf.kanOntslagOnbevoegde = true ∧ Voogdijverzoeker.geenBelanghebbende.kanOntslagOnbevoegde = false := by cases v <;> decide

/-- Van wie het verzoek van art. 1:299a uitgaat. -/
@[artikel "1:299a" 1, artikel "1:299a" 2, artikel "1:299a" 3]
inductive Pleegverzoeker where
  /-- Lid 1 en 2: wie het kind in zijn gezin verzorgt; zijn er meer verzorgers, dan "slechts door dezen gemeenschappelijk" (`allen`). -/
  | verzorgers (allen : Bool)
  /-- Lid 3. -/
  | raad
  | iemandAnders
  deriving DecidableEq, Repr

@[artikel "1:299a" 1, artikel "1:299a" 2, artikel "1:299a" 3]
def Pleegverzoeker.kan : Pleegverzoeker → Bool
  | .verzorgers allen => allen
  | .raad => true
  | .iemandAnders => false

/-- Een verzoek om de verzorger van een kind, of een rechtspersoon, in plaats van de voogd te benoemen (art. 1:299a). -/
@[artikel "1:299a" 1, artikel "1:299a" 2, artikel "1:299a" 3, artikel "1:299a" 4, artikel "1:299a" 6]
structure Pleegvoogdijverzoek where
  door : Pleegverzoeker := .verzorgers true
  inGezinSinds : Datum
  verzoek : Datum
  /-- Lid 1 en 6: met instemming van de voogd, of van beide voogden. -/
  instemmingVoogd : Bool := true
  /-- Geplaatst uit hoofde van een ondertoezichtstelling of voorlopige voogdij. -/
  viaMaatregel : Bool := false
  belangKind : Bool
  /-- Lid 4: het is "genoegzaam gebleken, dat de voogd niet bereid is zich van zijn bediening te doen ontslaan". -/
  voogdWilNietWeg : Bool
  /-- Wiens benoeming wordt verzocht: de verzorger, of "een rechtspersoon als bedoeld in artikel 302". -/
  voorgesteld : Voogdkandidaat := {}
  deriving DecidableEq, Repr

/-- Art. 1:299a: kan de kinderrechter de voogdij aan een ander opdragen? Na een jaar verzorging in het gezin, als dat in het belang van het kind is en de voogd niet uit zichzelf opstapt. -/
@[artikel "1:299a" 1, artikel "1:299a" 2, artikel "1:299a" 3, artikel "1:299a" 4, artikel "1:299a" 6]
def Pleegvoogdijverzoek.toewijsbaar (p : Pleegvoogdijverzoek) : Bool :=
  p.door.kan && pleegjaar p.inGezinSinds p.verzoek && p.instemmingVoogd && !p.viaMaatregel && p.belangKind && p.voogdWilNietWeg

/-- Wie de kinderrechter dan benoemt. -/
@[artikel "1:299a" 4]
inductive Pleegvoogdkeuze where
  /-- "Bij voorkeur degene wiens benoeming wordt verzocht"; hij mag met reden een ander kiezen. -/
  | voorgesteldeBijVoorkeur
  /-- De voorgestelde is niet bevoegd. -/
  | iemandAnders
  deriving DecidableEq, Repr

/-- Art. 1:299a lid 1 en 4: wie wordt voogd? `none`: het verzoek wordt afgewezen. -/
@[artikel "1:299a" 1, artikel "1:299a" 4]
def Pleegvoogdijverzoek.benoemt (p : Pleegvoogdijverzoek) (kind : Asielkind := {}) : Option Pleegvoogdkeuze := if !p.toewijsbaar then none else some (if p.voorgesteld.kan kind p.verzoek.nr then .voorgesteldeBijVoorkeur else .iemandAnders)

/-- Art. 1:299a lid 5: is dit verzoek gedaan en is er nog niet "bij gewijsde" op beslist? De dag van het gewijsde telt nog mee, zoals in `art1_336a_afwijzingTot`. Zolang "blijft het tweede lid van artikel 336a buiten toepassing" (`Weghaler.toestemming`). -/
@[artikel "1:299a" 5]
def art1_299a_lid5_loopt (v : Option Maatregelverzoek) (op : Dag) : Bool := v.any fun m => decide (m.aanhangig ≤ op) && m.gewijsde.all fun g => decide (op ≤ g)

/-- **Wil een van de twee pleegouders niet meedoen, dan kan de raad het verzoek nog doen.** Staat de pleegouder onder curatele, dan kan de voogdij wel weg bij de voogd, maar niet naar haar, en ook niet als de rechtbank haar de voogdij over dit kind eerder afnam (art. 1:335). -/
theorem art1_299a_raad : let p : Pleegvoogdijverzoek := { inGezinSinds := ⟨2023, 2, 9⟩, verzoek := ⟨2024, 2, 9⟩, belangKind := true, voogdWilNietWeg := true }
    p.benoemt = some .voorgesteldeBijVoorkeur ∧ { p with door := .verzorgers false }.benoemt = none ∧ { p with door := .raad }.benoemt = some .voorgesteldeBijVoorkeur ∧ { p with door := .iemandAnders }.benoemt = none ∧ { p with voorgesteld := { onbevoegd := true } }.benoemt = some .iemandAnders ∧
    { p with voorgesteld := { soort := .gecertificeerdeInstelling } }.benoemt = some .voorgesteldeBijVoorkeur ∧ { p with verzoek := ⟨2024, 2, 8⟩ }.benoemt = none ∧ { p with viaMaatregel := true }.benoemt = none ∧ { p with instemmingVoogd := false }.benoemt = none ∧ { p with belangKind := false }.benoemt = none ∧
    { p with voogdWilNietWeg := false }.benoemt = none ∧ { p with voorgesteld := { eerderVerlies := some .beeindiging327 } }.benoemt = some .iemandAnders := by decide +kernel

/-- Een bericht van de ambtenaar van de burgerlijke stand aan de rechtbank (art. 1:301). -/
@[artikel "1:301" 1, artikel "1:301" 2]
inductive Rechtbankbericht where
  /-- Lid 1 onder a: iemand met minderjarige kinderen is overleden. -/
  | overlijden
  /-- Lid 1 onder b: een kind is geboren over wie de moeder niet van rechtswege het gezag heeft. -/
  | geboorte
  /-- Lid 2: het huwelijk van de overledene was "gerechtelijk ontbonden", of hij was van tafel en bed gescheiden. -/
  | scheiding
  deriving DecidableEq, Repr

/-- Art. 1:301: wat hij meldt. De scheiding alleen als de andere ouder nog leeft. -/
@[artikel "1:301" 1, artikel "1:301" 2]
def art1_301_berichten (overledenMetMinderjarigeKinderen gescheiden andereOuderLeeft geborenMoederZonderGezag : Bool) : List Rechtbankbericht :=
  (if overledenMetMinderjarigeKinderen then .overlijden :: (if gescheiden && andereOuderLeeft then [.scheiding] else []) else []) ++ if geborenMoederZonderGezag then [.geboorte] else []

/-- Art. 1:301 lid 1: deed hij dat "onverwijld"? -/
@[artikel "1:301" 1]
def art1_301_opTijd (kon : Dag) (gemeld : Option Dag) : Bool := zonderUitstel kon gemeld

/-- Art. 1:301 lid 2, tweede zin: zendt de rechtbank het bericht door? Als een andere rechtbank over de scheiding besliste. -/
@[artikel "1:301" 2]
def art1_301_doorzenden (ontvangendeRechtbank scheidingsrechtbank : String) : Bool := ontvangendeRechtbank != scheidingsrechtbank

/-- **Bevalt een meisje van zeventien, dan gaat er bericht naar de rechtbank, ook als haar man het gezag heeft; bevalt een volwassene die niet onder curatele staat, dan niet.** -/
theorem art1_301_jongeMoeder (o : Datum) (g : Datum) (r : Ouderrelatie) (h : r = .eenOuder false ∨ r = .gehuwdOfPartners) :
    art1_301_berichten false false false (!({ relatie := r, moederOnbevoegd := art1_246_onbevoegd g o } : Gezin).gezag.contains .moeder) = if art1_246_onbevoegd g o then [.geboorte] else [] := by
  cases k : art1_246_onbevoegd g o <;> rcases h with h | h <;> subst h <;> decide

/-- **Sterft een gescheiden vader, dan hoort de rechtbank ook van de scheiding, zolang de moeder leeft**, en stuurt zij het door naar de rechtbank die de scheiding uitsprak. -/
theorem art1_301_gescheiden (g l : Bool) (d : Dag) : art1_301_berichten true true true false = [.overlijden, .scheiding] ∧ art1_301_berichten true true false false = [.overlijden] ∧ art1_301_berichten true false l false = [.overlijden] ∧ art1_301_berichten false g l false = [] ∧
    art1_301_doorzenden "Den Haag" "Utrecht" = true ∧ art1_301_doorzenden "Den Haag" "Den Haag" = false ∧ art1_301_opTijd d (some (d + 1)) = false ∧ art1_301_opTijd d (some d) = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide, by decide, by simp [art1_301_opTijd, zonderUitstel], by simp [art1_301_opTijd, zonderUitstel]⟩

/-- **Een instelling met voorlopige voogdij hoeft geen boedelbeschrijving in te leveren, een gewone voogd wel.** Art. 1:283 (kosteloos), 1:303, 1:304 (bestuurders) en 1:306 (buitenland) gelden voor haar evenmin. -/
theorem art1_306a_boedel (b : Dag) (s : Voogdsoort) (v d t : Bool) (n : Nat) (a : Option Bool) : ((some b).filter fun _ => art1_306a_vanToepassing true).bind (Voogdopgave.boedelbeschrijving.uiterlijk ·) = none ∧
    ((some b).filter fun _ => art1_306a_vanToepassing false).bind (Voogdopgave.boedelbeschrijving.uiterlijk ·) = Voogdopgave.boedelbeschrijving.uiterlijk b ∧
    art1_283_zonderAdvocaatEnKosteloos s v true = false ∧ art1_283_stukkenKosteloos s v d true = false ∧ art1_306_magPlaatsen s d t true = true ∧ art1_306_magPlaatsen .gecertificeerdeInstelling true false = false ∧
    art1_303_heeft .gecertificeerdeInstelling v a true = none ∧ art1_303_heeft .natuurlijkPersoon v a true = some v ∧ art1_304_bestuurderAansprakelijk s n d true = 0 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl, rfl, rfl, ?_⟩ <;> simp [art1_304_bestuurderAansprakelijk, art1_283_zonderAdvocaatEnKosteloos, art1_283_stukkenKosteloos, art1_306_magPlaatsen, art1_306a_vanToepassing]

/-! ## Ontslag, onbevoegdheid en beëindiging (art. 1:322–1:335) -/

/-- Art. 1:322 lid 1: wanneer een voogd ontslag kan krijgen. -/
@[artikel "1:322" 1]
inductive Ontslaggrond where
  /-- Onder a: een lichamelijk of geestelijk gebrek dat na de aanvang is opgekomen; `nietMeerInStaat`: hij toont aan dat hij daardoor "niet meer in staat is" zijn taak waar te nemen. -/
  | gebrekSindsAanvang (nietMeerInStaat : Bool)
  /-- Onder b. -/
  | pensioenleeftijd
  /-- Onder c: een ander is schriftelijk bereid, en de rechtbank vindt de overneming in het belang van het kind. -/
  | overname (bevoegd inBelangKind : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:322: het ontslag. Lid 2: twee voogden samen alleen als zij allebei weg willen. -/
@[artikel "1:322" 1, artikel "1:322" 2]
def Ontslaggrond.mogelijk (o : Ontslaggrond) (gezamenlijk beidenWillen : Bool) : Bool :=
  (!gezamenlijk || beidenWillen) && match o with
    | .gebrekSindsAanvang nietMeerInStaat => nietMeerInStaat
    | .pensioenleeftijd => true
    | .overname bevoegd belang => bevoegd && belang

/-- **Een voogd met een slechte knie die zijn taak nog aankan, krijgt geen ontslag; op zijn pensioenleeftijd wel**, maar niet als zijn medevoogd wil blijven. -/
theorem art1_322_knie (o : Ontslaggrond) (b : Bool) : (Ontslaggrond.gebrekSindsAanvang false).mogelijk false b = false ∧ (Ontslaggrond.gebrekSindsAanvang true).mogelijk false b = true ∧ Ontslaggrond.pensioenleeftijd.mogelijk false b = true ∧ o.mogelijk true false = false ∧
    (Ontslaggrond.overname true true).mogelijk true true = true ∧ (Ontslaggrond.overname true false).mogelijk false b = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Ontslaggrond omdat "art. 1:322 lid 1 b: de pensioengerechtigde leeftijd"

/-- **Bij misbruik door een van twee voogden gaat de ander vanzelf door; gaan zij uit elkaar, dan kiest de rechter, en per kind.** Sterft een van hen, dan hoeft er geen rechter aan te pas te komen. -/
theorem art1_323_perKind (k : String) (b : List String) : naGezamenlijkeVoogdij .beeindigingVanEen = .anderVanRechtswege ∧ naGezamenlijkeVoogdij .overlijden = .anderVanRechtswege ∧ naGezamenlijkeVoogdij .opVerzoek = .rechterKiestEenVanBeiden ∧ naGezamenlijkeVoogdij .gezagAanOuders = .ouders ∧
    naGezamenlijkeVoogdij .beiden = .rechterVoorziet ∧ naGezamenlijkeVoogdij .andereVoogd299a = .nieuweVoogd ∧ art1_323_gezagOver .eenVoogd "Anna" "Bram" ["Kim"] "Kim" = some "Anna" ∧ art1_323_gezagOver .voogdenSamen "Anna" "Bram" ["Kim"] "Lars" = some "Bram" ∧
    art1_323_gezagOver .iemandAnders "Anna" "Bram" b k = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl⟩

/-- Art. 1:324 lid 1 en 3: ontslaat en vervangt de rechtbank een onbevoegde voogd (`onbevoegd`: art. 1:246)? Niet als zijn medevoogd alleen doorgaat; is die ook onbevoegd, dan wel. Een ouder die onbevoegd is, wordt niet ontslagen, maar kan het gezag niet uitoefenen (art. 1:253q). -/
@[artikel "1:324" 1, artikel "1:324" 3]
def art1_324_ontslag (onbevoegd gezamenlijk : Bool) (medevoogdOokOnbevoegd : Bool := false) : Bool := onbevoegd && !art1_297_lid4_anderAlleen gezamenlijk onbevoegd medevoogdOokOnbevoegd

/-- **Komen beide voogden onder curatele, dan ontslaat de rechtbank hen; een van de twee niet, want dan gaat de ander door.** -/
theorem art1_324_beiden (g m : Bool) : let curatele := art1_246_onbevoegd ⟨1980, 1, 1⟩ ⟨2024, 2, 9⟩ [{ uitgesproken := Datum.nr ⟨2024, 1, 1⟩ }]
    art1_324_ontslag curatele false = true ∧ art1_324_ontslag curatele true = false ∧ art1_324_ontslag curatele true true = true ∧ art1_297_lid4_anderAlleen true curatele false = true ∧ art1_324_ontslag false g m = false := by
  have h : art1_246_onbevoegd ⟨1980, 1, 1⟩ ⟨2024, 2, 9⟩ [{ uitgesproken := Datum.nr ⟨2024, 1, 1⟩ }] = true := by decide +kernel
  simp only [h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:326 lid 1 (en lid 2: afdeling 4 geldt overeenkomstig): kan een kind onder voogdij onder toezicht komen? Alleen bij een natuurlijk persoon als voogd, op de grond van art. 1:255. -/
@[artikel "1:326" 1, artikel "1:326" 2]
def art1_326_mogelijk (voogd : Voogdsoort) (f : Toezichtsfeiten) : Bool := voogd == .natuurlijkPersoon && f.grond

/-- Art. 1:326 lid 2: kan de voogd dit bij de kinderrechter verzoeken? Hij heeft in afdeling 4 de plaats van de ouder met gezag, "met dien verstande" dat hij de ondertoezichtstelling en de verlenging ook zelf kan vragen, zonder dat de raad of de instelling het eerst moet nalaten. -/
@[artikel "1:326" 2]
def art1_326_voogdMagVerzoeken (b : Kinderrechtbesluit) (eersteDoetHetNiet : Bool) : Bool := b == .ondertoezichtstelling || b == .verlengingToezicht || (b.inAfdeling4 && b.magVerzoeken .ouderMetGezag eersteDoetHetNiet)

/-- **Een voogd kan zelf om toezicht vragen, een ouder pas als de raad het niet doet.** Voor een kind onder voogdij van een instelling is er geen toezicht. -/
theorem art1_326_voogdZelf (f : Toezichtsfeiten) : art1_326_voogdMagVerzoeken .ondertoezichtstelling false = true ∧ Kinderrechtbesluit.ondertoezichtstelling.magVerzoeken .ouderMetGezag false = false ∧ art1_326_voogdMagVerzoeken .verlengingToezicht false = true ∧
    Kinderrechtbesluit.verlengingToezicht.magVerzoeken .ouderMetGezag false = false ∧ art1_326_voogdMagVerzoeken .vervallenAanwijzing false = true ∧ art1_326_voogdMagVerzoeken .beeindigingGezag true = false ∧ art1_326_voogdMagVerzoeken .uithuisplaatsing true = false ∧ art1_326_mogelijk .natuurlijkPersoon f = f.grond ∧
    art1_326_mogelijk .gecertificeerdeInstelling f = false ∧ art1_326_mogelijk .aanvaardeRechtspersoon f = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_, rfl, rfl⟩
  simp [art1_326_mogelijk]

/-- De feiten bij beëindiging van de voogdij van een rechtspersoon. -/
@[artikel "1:328"]
structure Rechtspersoonsfeiten where
  ernstigBedreigd : Bool
  /-- Onder a: geen verantwoorde hulp naar art. 4.1.1 lid 2 Jeugdwet. -/
  nietVerantwoord : Bool
  /-- Onder b: de raad niet "overeenkomstig artikel 305" op de hoogte gehouden. Art. 1:305 is vervallen. -/
  raadNietIngelicht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:328, naar de letter. -/
@[artikel "1:328"]
def art1_328_letterlijk (f : Rechtspersoonsfeiten) : Bool := f.ernstigBedreigd && (f.nietVerantwoord || f.raadNietIngelicht)

/-- Art. 1:328 zoals het nu kan werken: onder b verwijst naar een plicht die niet meer bestaat, dus alleen onder a blijft over. -/
@[artikel "1:328"]
def art1_328_werkzaam (f : Rechtspersoonsfeiten) : Bool := f.ernstigBedreigd && f.nietVerantwoord

/-- **Art. 1:328 onder b is leeg**: de lezingen verschillen precies als een instelling de raad niet inlicht en verder verantwoord werkt. -/
theorem art1_328_verschil (f : Rechtspersoonsfeiten) :
    art1_328_letterlijk f ≠ art1_328_werkzaam f ↔ f.ernstigBedreigd = true ∧ f.nietVerantwoord = false ∧ f.raadNietIngelicht = true := by
  obtain ⟨a, b, c⟩ := f; cases a <;> cases b <;> cases c <;> decide

/-- Art. 1:327 en 1:328 (en 1:302 lid 4): kan de rechtbank de voogdij beëindigen? Van "een natuurlijk persoon" op de gronden van art. 1:327, van een rechtspersoon alleen op die van art. 1:328. -/
@[artikel "1:327", artikel "1:328", artikel "1:302" 4]
def voogdijBeeindigen (voogd : Voogdsoort) (f : Beeindigingsfeiten) (r : Rechtspersoonsfeiten) : Bool := if voogd.valtOnder 328 then art1_328_werkzaam r else art1_266_327_kanBeeindigen .voogdij f

/-- **Misbruik van het gezag is bij een oom als voogd een grond, bij een instelling op zichzelf niet.** Bij haar telt of het kind ernstig wordt bedreigd en de instelling niet verantwoord werkt. -/
theorem art1_327_misbruik (f : Beeindigingsfeiten) (r : Rechtspersoonsfeiten) (h : f.gezagMisbruikt = true) : voogdijBeeindigen .natuurlijkPersoon f r = true ∧ voogdijBeeindigen .gecertificeerdeInstelling f { r with nietVerantwoord := false } = false ∧
    voogdijBeeindigen .aanvaardeRechtspersoon f { r with ernstigBedreigd := false } = false ∧ voogdijBeeindigen .gecertificeerdeInstelling f { r with ernstigBedreigd := true, nietVerantwoord := true } = true := by
  refine ⟨by simp [voogdijBeeindigen, Voogdsoort.valtOnder, art1_266_327_kanBeeindigen, h], ?_, ?_, ?_⟩ <;> simp [voogdijBeeindigen, Voogdsoort.valtOnder, art1_302_lid4_vanToepassing, art1_328_werkzaam]

vereist Jeugdwet art "4.1.1" lid 2 voor art1_328_werkzaam omdat "art. 1:328 onder a: verantwoorde hulp"
vereist WetOpnemingBuitenlandseKinderenTerAdoptie art "2" voor Beeindigingsfeiten omdat "art. 1:327 onder c: de beginseltoestemming"

/-- Wie beëindiging of schorsing van de voogdij kan vragen. -/
@[artikel "1:329" 1, artikel "1:329" 2, artikel "1:331" 3]
inductive VerzoekerVoogdijeinde where
  | raad
  | openbaarMinisterie
  | verwant (v : Verwantschap)
  /-- Verzorgers in het gezin; `na336a`: "artikel 336a heeft toepassing gevonden": de voogd wilde het verblijf wijzigen en had daarvoor hun toestemming nodig. Of zij die gaven, zegt het lid niet. -/
  | verzorger (na336a : Bool)
  | voogdZelf
  deriving DecidableEq, Repr

/-- Art. 1:329 lid 1 en 2: de raad, het openbaar ministerie en bloed- of aanverwanten tot en met de vierde graad; verzorgers alleen als art. 1:336a is toegepast. -/
@[artikel "1:329" 1, artikel "1:329" 2, artikel "1:331" 3]
def VerzoekerVoogdijeinde.bevoegd : VerzoekerVoogdijeinde → Bool
  | .raad | .openbaarMinisterie => true
  | .verwant v => v.totEnMet 4
  | .verzorger na336a => na336a
  | .voogdZelf => false

/-- **Een neef kan de voogdij laten beëindigen, een achterneef niet.** Het gezag van een ouder kunnen alleen de raad, het openbaar ministerie en, als de raad het niet doet, wie het kind een jaar verzorgt laten beëindigen (art. 1:267); familie als zodanig staat daar niet bij. -/
theorem art1_329_familie (p : Jeugdpartij) (e : Bool) (h : Kinderrechtbesluit.beeindigingGezag.magVerzoeken p e = true) : (VerzoekerVoogdijeinde.verwant ⟨2, 2⟩).bevoegd = true ∧ (VerzoekerVoogdijeinde.verwant ⟨3, 2⟩).bevoegd = false ∧ VerzoekerVoogdijeinde.raad.bevoegd = true ∧ VerzoekerVoogdijeinde.openbaarMinisterie.bevoegd = true ∧ VerzoekerVoogdijeinde.voogdZelf.bevoegd = false ∧
    (p = .raad ∨ p = .openbaarMinisterie ∨ (p = .verzorger true ∧ e = true)) := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, ?_⟩
  revert h
  cases p <;> cases e <;> simp [Kinderrechtbesluit.magVerzoeken, Kinderrechtbesluit.rechtstreeks, Kinderrechtbesluit.subsidiair]

/-- Art. 1:329 lid 3: kan de rechtbank de voogdij ambtshalve beëindigen? "In het geval, bedoeld in artikel 367": de kantonrechter meldde de raad een verzuim en de raad legde de rechtbank daarna de vraag voor (`voorgelegd`). -/
@[artikel "1:329" 3]
def art1_329_ambtshalve (verzuimen : List Bewindsverzuim) (gemeld voorgelegd : Option Dag) : Bool := (art1_365_raadLegtVoor verzuimen gemeld).isSome && gemeld.any fun g => voorgelegd.any fun d => decide (g ≤ d)

/-- **Na een melding van de kantonrechter beslist de rechtbank ook als de raad geen beëindiging vraagt**, maar zij moet de zaak wel van de raad hebben gekregen. -/
theorem art1_329_naMelding (v : List Bewindsverzuim) (g o : Option Dag) : art1_329_ambtshalve [.ontrouw] (some (Datum.nr ⟨2024, 2, 9⟩)) (some (Datum.nr ⟨2024, 3, 1⟩)) = true ∧ art1_329_ambtshalve v g none = false ∧ art1_329_ambtshalve [.ontrouw] (some (Datum.nr ⟨2024, 3, 1⟩)) (some (Datum.nr ⟨2024, 3, 1⟩)) = true ∧ art1_329_ambtshalve [.ontrouw] (some (Datum.nr ⟨2024, 3, 1⟩)) (some (Datum.nr ⟨2024, 2, 1⟩)) = false ∧ art1_329_ambtshalve v none o = false ∧ art1_329_ambtshalve [] g o = false := by
  refine ⟨by decide +kernel, by simp [art1_329_ambtshalve], by decide +kernel, by decide +kernel, by simp [art1_329_ambtshalve], rfl⟩

/-- Art. 1:331 lid 1: schorsing van een natuurlijk persoon als voogd, op dezelfde gronden als bij een ouder (art. 1:268 lid 1). "Geheel of gedeeltelijk": `Schorsingsomvang`. -/
@[artikel "1:331" 1]
def art1_331_kanSchorsen (voogd : Voogdsoort) (s : Spoedgrond) (leeftijd : Nat) (kanBelangenWaarderen gevaar geweigerd : Bool) : Bool :=
  voogd == .natuurlijkPersoon && art1_268_kanSchorsen s leeftijd kanBelangenWaarderen gevaar geweigerd

/-- Art. 1:331 lid 2: wie de voogdij uitoefent tijdens de schorsing: de andere voogd alleen, tenzij de kinderrechter een instelling met de voorlopige voogdij belast. Gekozen lezing: zijn beiden geschorst of was er maar een voogd, dan krijgt een instelling de voorlopige voogdij, zoals bij ouders
(art. 1:268 lid 3); art. 1:331a gaat daarvan uit. Andere lezing: art. 1:331 zelf regelt dat niet, en dan moet zij apart worden gevraagd (art. 1:241). -/
@[artikel "1:331" 2, artikel "1:331a"]
def art1_331_opvolger (gezamenlijk beideGeschorst instellingBelast : Bool) : Opvolger := if gezamenlijk && !beideGeschorst && !instellingBelast then .voogd else .voorlopigeVoogdijInstelling

/-- Art. 1:331 lid 1 en 2: wie dit onderdeel van het gezag uitoefent zolang de schorsing duurt; `none`: de voogd zelf, want in zoverre is hij niet geschorst. -/
@[artikel "1:331" 1, artikel "1:331" 2]
def art1_331_uitoefening (s : Schorsingsomvang) (o : Gezagsonderdeel) (gezamenlijk beideGeschorst instellingBelast : Bool) : Option Opvolger := if s.raakt o then some (art1_331_opvolger gezamenlijk beideGeschorst instellingBelast) else none

/-- Art. 1:331 lid 2, slotzin: belast de kinderrechter een instelling met de voorlopige voogdij, dan "is ook het gezag van deze andere voogd geschorst". -/
@[artikel "1:331" 2]
def art1_331_andereGeschorst (gezamenlijk beideGeschorst instellingBelast : Bool) : Bool := art1_268_lid2_andereGeschorst gezamenlijk beideGeschorst instellingBelast

/-- Art. 1:331 lid 4: geldt de schorsing nog? Zij vervalt drie maanden na de beschikking, tenzij voor die tijd om beëindiging van de voogdij is verzocht, zoals bij een ouder (art. 1:268 lid 5). -/
@[artikel "1:331" 4]
def art1_331_lid4_geldt (beschikking op : Dag) (beeindigingVerzocht : Option Dag) (afloop : Option Schorsingsafloop) : Bool := art1_268_lid5_geldt beschikking op beeindigingVerzocht afloop

/-- **Zijn beide voogden geschorst, dan oefent geen van hen de voogdij uit.** Is maar een van hen geschorst, dan gaat de ander door, tenzij er een instelling komt; dan is ook hij geschorst. Een instelling zelf kan zo niet worden geschorst. -/
theorem art1_331_beiden (b i k g w : Bool) (s : Spoedgrond) (l : Nat) : art1_331_opvolger true true i = .voorlopigeVoogdijInstelling ∧ art1_331_opvolger true false false = .voogd ∧ (art1_331_opvolger true b i == .voogd) = !art1_331_andereGeschorst true b i ∧
    art1_331_uitoefening (.gedeeltelijk [.persoon]) .bewindOverVermogen true b i = none ∧ art1_331_uitoefening .geheel .bewindOverVermogen true false false = some .voogd ∧ art1_331_kanSchorsen .gecertificeerdeInstelling s l k g w = false ∧
    art1_331_kanSchorsen .natuurlijkPersoon ⟨true, true, true⟩ l k g w = true ∧ art1_331_lid4_geldt (Datum.nr ⟨2024, 1, 9⟩) (Datum.nr ⟨2024, 4, 9⟩) none none = true ∧ art1_331_lid4_geldt (Datum.nr ⟨2024, 1, 9⟩) (Datum.nr ⟨2024, 4, 10⟩) none none = false := by
  refine ⟨rfl, rfl, by cases b <;> cases i <;> decide, by cases b <;> cases i <;> decide, by decide, rfl, by simp [art1_331_kanSchorsen, art1_268_kanSchorsen, Spoedgrond.aanwezig], by decide +kernel, by decide +kernel⟩

/-- Art. 1:331a en 1:332a: kan de rechtbank zelf onder toezicht stellen "in plaats van schorsing", of als zij "een verzoek tot beëindiging van de voogdij afwijst"? Er staat niet bij op welke grond; omdat zij naar art. 1:255 verwijzen, is die van dat artikel hier wel gevraagd. Gekozen lezing: alleen bij een natuurlijk persoon als voogd, omdat art. 1:326 lid 1 toezicht alleen bij "natuurlijke personen" kent. Andere lezing: na art. 1:332a ook bij een instelling, want dat artikel maakt geen onderscheid. -/
@[artikel "1:331a", artikel "1:332a"]
def art1_331a_toezicht (voogd : Voogdsoort) (g : Gezagsuitkomst) (f : Toezichtsfeiten) : Bool := art1_326_mogelijk voogd f && art1_267a_toezichtInPlaatsVan g f

/-- Art. 1:334 lid 1 en 3: voorziet de rechtbank bij beëindiging meteen in het gezag? Ja, tenzij de andere voogd alleen verdergaat. -/
@[artikel "1:334" 1, artikel "1:334" 3]
def art1_334_rechtbankVoorziet (gezamenlijk slechtsEenVoogd : Bool) : Bool := !(gezamenlijk && slechtsEenVoogd)

/-- Art. 1:334 lid 2: kan iemand vragen met het gezag te worden belast? Wie daartoe bevoegd is, "tijdens het onderzoek schriftelijk", zoals bij art. 1:275 lid 2. -/
@[artikel "1:334" 2]
def art1_334_lid2_kanVragen (bevoegd onderzoekLoopt schriftelijk : Bool) : Bool := art1_275_lid2_kanVragen bevoegd onderzoekLoopt schriftelijk

/-- **Beëindigt de rechtbank de voogdij, dan geeft zij het kind meteen een ander, of het houdt zijn tweede voogd.** Wijst zij het verzoek af, dan kan zij toezicht instellen, behalve bij een instelling als voogd; wijst zij het toe, dan niet. -/
theorem art1_334_geenGat (f : Toezichtsfeiten) (g s o : Bool) : art1_334_rechtbankVoorziet false s = true ∧ art1_334_rechtbankVoorziet true false = true ∧ art1_334_rechtbankVoorziet true true = false ∧ naGezamenlijkeVoogdij .beeindigingVanEen = .anderVanRechtswege ∧
    art1_331a_toezicht .natuurlijkPersoon (.beeindiging false) f = f.grond ∧ art1_331a_toezicht .natuurlijkPersoon (.beeindiging true) f = false ∧ art1_331a_toezicht .natuurlijkPersoon (.schorsing true) f = false ∧ art1_331a_toezicht .natuurlijkPersoon (.schorsing false) f = f.grond ∧
    art1_331a_toezicht .gecertificeerdeInstelling (.beeindiging false) f = false ∧ art1_334_lid2_kanVragen true true true = true ∧ art1_334_lid2_kanVragen g false s = false ∧ art1_334_lid2_kanVragen g o false = false ∧ art1_334_lid2_kanVragen false o s = false := by
  refine ⟨rfl, rfl, rfl, rfl, by simp [art1_331a_toezicht, art1_326_mogelijk, art1_267a_toezichtInPlaatsVan], by simp [art1_331a_toezicht, art1_326_mogelijk, art1_267a_toezichtInPlaatsVan], by simp [art1_331a_toezicht, art1_326_mogelijk, art1_267a_toezichtInPlaatsVan], by simp [art1_331a_toezicht, art1_326_mogelijk, art1_267a_toezichtInPlaatsVan], rfl, rfl,
    by simp [art1_334_lid2_kanVragen, art1_275_lid2_kanVragen], by simp [art1_334_lid2_kanVragen, art1_275_lid2_kanVragen], by simp [art1_334_lid2_kanVragen, art1_275_lid2_kanVragen]⟩

/-- **Een ouder kan in zijn gezag worden hersteld, een natuurlijk persoon als voogd na beëindiging nooit.** Na ontslag kan hij wel terugkomen, en een instelling altijd. -/
theorem art1_335_onherstelbaar : art1_277_herstel true true false false false = true ∧ art1_335_herbenoembaar .beeindiging327 = false ∧ art1_335_herbenoembaar .ontslag = true ∧ art1_335_herbenoembaar .beeindiging328 = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Verblijf bij pleegouders (art. 1:336a) -/

/-- Hoe de rechter over het weghalen van een kind uit een pleeggezin beslist, als de verzorgers weigeren en zij het kind een jaar hebben. -/
@[artikel "1:253s" 2, artikel "1:265i" 2, artikel "1:336a" 2]
inductive Weghaler where
  | ouders
  | gecertificeerdeInstelling
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:253s lid 2 en 1:265i lid 2: toestemming tenzij weigering noodzakelijk is voor het kind. Art. 1:336a lid 2: geen toestemming tenzij het weghalen noodzakelijk is, en helemaal niet zolang een verzoek van art. 1:299a loopt (`verzoek299aLoopt`: `art1_299a_lid5_loopt`). -/
@[artikel "1:253s" 2, artikel "1:265i" 2, artikel "1:336a" 2, artikel "1:299a" 5]
def Weghaler.toestemming (w : Weghaler) (blijvenNoodzakelijk weghalenNoodzakelijk : Bool) (verzoek299aLoopt : Bool := false) : Bool := match w with
  | .ouders | .gecertificeerdeInstelling => !blijvenNoodzakelijk
  | .voogd => weghalenNoodzakelijk && !verzoek299aLoopt

/-- **Bij twijfel gaat het kind mee met zijn ouders, maar blijft het tegen zijn voogd bij de pleegouders.** De uitgangspunten van art. 1:253s en 1:336a zijn elkaars omgekeerde. -/
theorem art1_336a_omgekeerd : Weghaler.ouders.toestemming false false = true ∧ Weghaler.voogd.toestemming false false = false := ⟨rfl, rfl⟩

/-- Art. 1:336a lid 1 en 4: heeft de voogd voor een ander verblijf de toestemming van de verzorgers nodig? Als het kind met instemming van de voogd (bij twee: van allebei) in hun gezin kwam en zij het ten minste een jaar verzorgen en opvoeden. -/
@[artikel "1:336a" 1, artikel "1:336a" 4]
def art1_336a_toestemmingNodig (instemmingAlleVoogden : Bool) (sinds op : Datum) : Bool := instemmingAlleVoogden && pleegjaar sinds op

/-- Art. 1:336a lid 1 en 2: mag de voogd het verblijf wijzigen? Met toestemming van alle verzorgers, of met die van de rechtbank ervoor in de plaats. -/
@[artikel "1:336a" 1, artikel "1:336a" 2]
def art1_336a_magWijzigen (instemmingAlleVoogden : Bool) (sinds op : Datum) (toestemmingAlleVerzorgers toestemmingRechtbank : Bool) : Bool := !art1_336a_toestemmingNodig instemmingAlleVoogden sinds op || toestemmingAlleVerzorgers || toestemmingRechtbank

/-- **Vragen de pleegouders zelf de voogdij, dan kan de voogd het kind niet meer met hulp van de rechtbank weghalen tot daarover onherroepelijk is beslist**, hoe nodig zij dat ook vindt. -/
theorem art1_336a_lopendVerzoek (b n : Bool) : let sinds : Datum := ⟨2023, 2, 9⟩; let nu : Datum := ⟨2024, 2, 9⟩; let verzoek : Maatregelverzoek := { aanhangig := nu.nr }
    art1_336a_magWijzigen true sinds nu false (Weghaler.voogd.toestemming b true (art1_299a_lid5_loopt (some verzoek) nu.nr)) = false ∧ art1_336a_magWijzigen true sinds nu false (Weghaler.voogd.toestemming b true (art1_299a_lid5_loopt none nu.nr)) = true ∧
    art1_299a_lid5_loopt (some { verzoek with gewijsde := some (nu.nr + 9) }) (nu.nr + 9) = true ∧ art1_299a_lid5_loopt (some { verzoek with gewijsde := some (nu.nr + 9) }) (nu.nr + 10) = false ∧ art1_299a_lid5_loopt (some verzoek) (nu.nr - 1) = false ∧ art1_336a_magWijzigen true sinds nu true false = true ∧ art1_336a_magWijzigen true sinds ⟨2024, 2, 8⟩ false false = true ∧
    art1_336a_magWijzigen false sinds nu false false = true ∧ Weghaler.voogd.toestemming b n true = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases b <;> cases n <;> decide +kernel

/-- Een verzoek dat na een afwijzing volgens art. 1:336a wordt gedaan. -/
@[artikel "1:336a" 3]
inductive Verblijfsverzoek where
  | ondertoezichtstelling
  | beeindigingVoogdij
  /-- Een verzoek van art. 1:299a. -/
  | andereVoogd299a
  | iets
  deriving DecidableEq, Repr

/-- Art. 1:336a lid 3: de laatste dag waarop de afwijzing geldt; `none`: het einde staat nog niet vast. De rechtbank bepaalt een termijn van hoogstens zes maanden; een van de drie genoemde verzoeken voor het einde daarvan houdt de beschikking in stand tot daarop bij gewijsde is beslist, zoals bij art. 1:253s lid 3. Lopen er meer, dan telt de laatste beslissing. -/
@[artikel "1:336a" 3]
def art1_336a_afwijzingTot (beschikking termijn : Dag) (verzoeken : List (Verblijfsverzoek × Maatregelverzoek)) : Option Dag :=
  (verzoeken.filter (·.1 != .iets)).foldl (fun tot v => tot.bind fun d => (art1_253s_afwijzingTot beschikking termijn (some v.2)).map (max d)) (art1_253s_afwijzingTot beschikking termijn none)

/-- **Vragen de pleegouders op tijd de voogdij, dan blijft het kind bij hen tot daarover is beslist.** Een maand te laat helpt niet meer, en een snelle beslissing maakt de termijn niet korter. -/
theorem art1_336a_lid3_opTijd : let b := Datum.nr ⟨2024, 1, 1⟩; let t := Datum.nr ⟨2024, 7, 1⟩; let v (w : Verblijfsverzoek) (a : Datum) (g : Option Datum) := (w, ({ aanhangig := a.nr, gewijsde := g.map (·.nr) } : Maatregelverzoek))
    art1_336a_afwijzingTot b t [v .andereVoogd299a ⟨2024, 6, 1⟩ none] = none ∧ art1_336a_afwijzingTot b t [v .andereVoogd299a ⟨2024, 6, 1⟩ (some ⟨2024, 11, 1⟩)] = some (Datum.nr ⟨2024, 11, 1⟩) ∧ art1_336a_afwijzingTot b t [v .beeindigingVoogdij ⟨2024, 8, 1⟩ (some ⟨2024, 11, 1⟩)] = some t ∧
    art1_336a_afwijzingTot b t [v .ondertoezichtstelling ⟨2024, 2, 1⟩ (some ⟨2024, 3, 1⟩)] = some t ∧ art1_336a_afwijzingTot b t [v .iets ⟨2024, 6, 1⟩ none] = some t ∧ art1_336a_afwijzingTot b (Datum.nr ⟨2025, 1, 1⟩) [] = some t ∧
    art1_336a_afwijzingTot b t [v .andereVoogd299a ⟨2024, 6, 1⟩ none, v .ondertoezichtstelling ⟨2024, 2, 1⟩ (some ⟨2024, 3, 1⟩)] = none ∧ art1_336a_afwijzingTot b t [v .andereVoogd299a ⟨2024, 6, 1⟩ (some ⟨2024, 9, 1⟩), v .ondertoezichtstelling ⟨2024, 2, 1⟩ (some ⟨2024, 11, 1⟩)] = some (Datum.nr ⟨2024, 11, 1⟩) := by decide +kernel

vereist Vreemdelingenwet2000 art "28" voor Voogdsoort.benoembaar omdat "art. 1:302 lid 2: de aanvraag van een asielvergunning"

end Wetgeving.BurgerlijkWetboek
