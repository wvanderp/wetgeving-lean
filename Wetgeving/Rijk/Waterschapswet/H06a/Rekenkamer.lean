import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer
import Wetgeving.Rijk.Waterschapswet.H04.Vereisten

/-!
# Waterschapswet, hoofdstuk VI0a en VIA § 2: de rekenkamer (art. 51aa–51ao), en ontslag van de ombudsman (51c lid 3 en 4)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Een eigen rekenkamer is sinds 1 januari 2024 verplicht. Onverenigbare betrekkingen (art. 51af en 51an), de eed (51ag), verboden handelingen (51ah) en openbaarheid van functies (51ae) staan in `H04/Vereisten.lean`.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 51aa–51ad: instelling, benoeming en einde -/

/-- Art. 51aa, 51ab, 51ac lid 2 en 3 en 51ai lid 1: is de rekenkamer goed ingericht? Zij moet er zijn, met een reglement voor haar werk. Met één lid is een plaatsvervanger verplicht; met meer leden een voorzitter en regels over vergaderen. -/
@[artikel "51aa", artikel "51ab", artikel "51ac" 2, artikel "51ac" 3, artikel "51ai" 1]
def rekenkamerInOrde (r : Gemeentewet.Rekenkamer) : Bool :=
  r.reglementWerkzaamheden && match r.leden with
    | 0 => false
    | 1 => decide (1 ≤ r.plaatsvervangers)
    | _ => r.voorzitter && r.reglementVergaderingen

/-- **Een rekenkamer van één persoon mag, als er een vervanger klaarstaat.** -/
theorem rekenkamer_eenLid (n : Nat) (v w g : Bool) : rekenkamerInOrde ⟨1, n + 1, v, w, g⟩ = w ∧ rekenkamerInOrde ⟨1, 0, v, w, g⟩ = false ∧ rekenkamerInOrde ⟨0, n, v, w, g⟩ = false ∧ rekenkamerInOrde ⟨n + 2, 0, v, w, g⟩ = (w && (v && g)) := by
  refine ⟨by simp [rekenkamerInOrde], by simp [rekenkamerInOrde], by simp [rekenkamerInOrde], rfl⟩

/-- Art. 51ac lid 1 en 4, 51c lid 1 en 51i lid 2: de eerste dag waarop een benoeming voor zes jaar niet meer geldt. -/
@[artikel "51ac" 1, artikel "51ac" 4, artikel "51c" 1, artikel "51i" 2]
def benoemingEindigt (ingang : Dag) : Dag := Kalender.jarenLater ingang 6

/-- Art. 51ac lid 5: het algemeen bestuur overlegt met de rekenkamer vóór elke (her)benoeming. -/
@[artikel "51ac" 5]
def art51ac_lid5_magBenoemen (overlegGevoerd : Bool) : Bool := overlegGevoerd

/-- Art. 51ac lid 6 en 7: moet of kan het algemeen bestuur een rekenkamerlid om deze reden ontslaan? -/
@[artikel "51ac" 6, artikel "51ac" 7]
def ontslagRekenkamer : Gemeentewet.Ontslagreden → Gemeentewet.Ontslagregel
  | .eigenVerzoek | .onverenigbareFunctie | .misdrijf | .insolventie | .vertrouwenGeschaad => .moet
  | .blijvendOngeschikt | .verbodenHandeling => .kan
  | .schuldsanering => .geenReden

/-- Art. 51c lid 3, 51j lid 2 en 51k lid 3: hetzelfde voor de ombudsman en leden van een ombudscommissie. -/
@[artikel "51c" 3, artikel "51j" 2, artikel "51k" 3]
def ontslagOmbudsman : Gemeentewet.Ontslagreden → Gemeentewet.Ontslagregel
  | .verbodenHandeling => .geenReden
  | .eigenVerzoek | .onverenigbareFunctie | .misdrijf | .insolventie | .schuldsanering | .vertrouwenGeschaad | .blijvendOngeschikt => .moet

/-- Art. 51ad lid 1 en 2: non-activiteit van een rekenkamerlid: verplicht bij voorlopige hechtenis en nog niet onherroepelijke uitspraken; mogelijk bij een gerechtelijk onderzoek of een ernstig vermoeden van een reden voor ontslag, behalve het eigen
verzoek (art. 51ac lid 6 onder a) en ongeschiktheid (lid 7 onder a). -/
@[artikel "51ad" 1, artikel "51ad" 2]
def nonactiviteitRekenkamer : Gemeentewet.Nonactiviteitsreden → Gemeentewet.Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie => .moet
  | .schuldsanering => .geenReden
  | .gerechtelijkOnderzoek => .kan
  | .ernstigVermoeden van => if van == .eigenVerzoek || van == .blijvendOngeschikt || ontslagRekenkamer van == .geenReden then .geenReden else .kan

/-- Art. 51c lid 4: non-activiteit van de ombudsman: alleen de verplichte gevallen, ook bij schuldsanering. -/
@[artikel "51c" 4]
def nonactiviteitOmbudsman : Gemeentewet.Nonactiviteitsreden → Gemeentewet.Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie | .schuldsanering => .moet
  | .gerechtelijkOnderzoek | .ernstigVermoeden _ => .geenReden

/-- **Schuldsanering kost de ombudsman zijn baan, een rekenkamerlid niet.** Een ombudsman die een verboden zaak met het waterschap doet, hoeft daarom juist niet weg. -/
theorem ontslag_verschil (r : Gemeentewet.Ontslagreden) : ontslagRekenkamer .schuldsanering = .geenReden ∧ ontslagOmbudsman .schuldsanering = .moet ∧ (ontslagOmbudsman r = .geenReden ↔ r = .verbodenHandeling) ∧ (ontslagRekenkamer r = .moet → ontslagOmbudsman r = .moet) ∧
    (ontslagRekenkamer r = .kan ↔ r = .blijvendOngeschikt ∨ r = .verbodenHandeling) ∧ nonactiviteitRekenkamer .schuldsanering = .geenReden ∧ nonactiviteitOmbudsman .schuldsanering = .moet ∧ nonactiviteitOmbudsman (.ernstigVermoeden r) = .geenReden ∧
    nonactiviteitRekenkamer (.ernstigVermoeden .misdrijf) = .kan ∧ nonactiviteitRekenkamer (.ernstigVermoeden .eigenVerzoek) = .geenReden := by cases r <;> decide

/-- Art. 51ad lid 3: duurt de non-activiteit op deze dag nog? Zij eindigt als de grond vervalt; bij lid 2 na zes maanden, telkens met ten hoogste drie maanden te verlengen. -/
@[artikel "51ad" 3]
def nonactiviteitGeldt (n : Gemeentewet.Nonactiviteit) (dag : Dag) : Bool :=
  decide (n.begin_ ≤ dag) && n.grondVervallen.all (fun d => decide (dag < d)) && match nonactiviteitRekenkamer n.reden with
    | .moet => true
    | .kan => decide (dag ≤ Kalender.maandenLater n.begin_ (6 + (n.verlengingen.map (min 3)).sum))
    | .geenReden => false

/-- Zes maanden, en een verlenging van tien maanden telt voor drie; voorarrest kent geen einddatum. -/
theorem nonactiviteit_termijnen : let d (m g : Nat) := Datum.nr ⟨2026, m, g⟩
    nonactiviteitGeldt { reden := .gerechtelijkOnderzoek, begin_ := d 1 1 } (d 7 1) = true ∧ nonactiviteitGeldt { reden := .gerechtelijkOnderzoek, begin_ := d 1 1 } (d 7 2) = false ∧ nonactiviteitGeldt { reden := .gerechtelijkOnderzoek, begin_ := d 1 1, verlengingen := [10] } (d 10 1) = true ∧
    nonactiviteitGeldt { reden := .gerechtelijkOnderzoek, begin_ := d 1 1, verlengingen := [10] } (d 10 2) = false ∧ nonactiviteitGeldt { reden := .voorlopigeHechtenis, begin_ := d 1 1 } (d 12 31) = true ∧
    nonactiviteitGeldt { reden := .voorlopigeHechtenis, begin_ := d 1 1, grondVervallen := some (d 3 1) } (d 3 1) = false ∧ benoemingEindigt (d 1 1) = Datum.nr ⟨2032, 1, 1⟩ := by decide +kernel

/-! ## Art. 51ai–51ak: werkwijze -/

/-- Hoe de rekenkamer haar reglement bekendmaakt (art. 51ai lid 2): op de wijze van "artikel 73, tweede lid". -/
@[artikel "51ai" 2]
def art51ai_verwijstNaar : String := "73"

/-- De artikelen van hoofdstuk IX § 5 over bekendmaking. Zij zijn op 1 juli 2021 alle vervallen; de Bekendmakingswet kwam ervoor in de plaats. -/
@[artikel "51ai" 2]
def vervallenBekendmaking : List String := ["73", "73a", "73b", "74", "75", "76"]

/-- **De rekenkamer moet haar reglement bekendmaken volgens een artikel dat niet meer bestond toen de plicht werd ingevoerd.** Art. 73 verviel op 1 juli 2021, art. 51ai geldt sinds 1 januari 2024. Het reglement hoeft het algemeen bestuur niet goed te keuren. -/
@[verkeerdeVerwijzing in "51ai" lid 2, staat "73" lid 2, bedoeld onbekend]
theorem art51ai_vervallenArtikel : vervallenBekendmaking.contains art51ai_verwijstNaar = true ∧ vervallenBekendmaking.length = 6 := by decide

/-- Art. 51ai lid 2: het reglement gaat "ter kennisneming" naar het algemeen bestuur; instemming is niet nodig. -/
@[artikel "51ai" 2]
def art51ai_lid2_geldt (vastgesteldDoorRekenkamer _bestuurAkkoord : Bool) : Bool := vastgesteldDoorRekenkamer

/-- Art. 51aj lid 1: het algemeen bestuur geeft na overleg de nodige middelen. -/
@[artikel "51aj" 1]
def art51aj_lid1_voldaan (overleg nodigeMiddelen : Bool) : Bool := overleg && nodigeMiddelen

/-- Art. 51aj lid 2 en 51f lid 1: het dagelijks bestuur neemt het personeel aan, op voordracht van de rekenkamer of de ombudsman. -/
@[artikel "51aj" 2, artikel "51f" 1]
def aanstellingGeldig (door : Orgaan) (opVoordracht : Bool) : Bool := door == .dagelijksBestuur && opVoordracht

/-- Art. 51aj lid 3: wie voor de rekenkamer werkt, werkt niet voor een ander orgaan van het waterschap, behalve als hij uitsluitend voor het algemeen bestuur werkt. -/
@[artikel "51aj" 3]
def art51aj_lid3_toegestaan (anderOrgaan : Option Orgaan) : Bool := anderOrgaan.all (· == .algemeenBestuur)

/-- Art. 51aj lid 4 en 51f lid 4: over dat werk leggen zij alleen aan de rekenkamer of de ombudsman verantwoording af. -/
@[artikel "51aj" 4, artikel "51f" 4]
def verantwoordingOverWerk (voorOmbudsman : Bool) : Gemeentewet.Verantwoordingsplaats := if voorOmbudsman then .ombudsman else .rekenkamer

/-- Art. 51ak en 51h: de vergoeding staat in een verordening van het algemeen bestuur. -/
@[artikel "51ak", artikel "51h"]
def vergoedingInVerordening (vastgesteldDoor : Orgaan) (bijVerordening : Bool) : Bool := bijVerordening && vastgesteldDoor == .algemeenBestuur

/-- **Het dagelijks bestuur neemt het personeel van zijn controleurs aan, maar kiest het niet**, en gaat niet over hun vergoeding. -/
theorem controleurs_onafhankelijk (o : Orgaan) (v a m : Bool) : (aanstellingGeldig o v = true ↔ o = .dagelijksBestuur ∧ v = true) ∧ (vergoedingInVerordening o v = true ↔ o = .algemeenBestuur ∧ v = true) ∧ (art51aj_lid3_toegestaan (some o) = true ↔ o = .algemeenBestuur) ∧
    art51aj_lid3_toegestaan none = true ∧ verantwoordingOverWerk false = .rekenkamer ∧ verantwoordingOverWerk true = .ombudsman ∧ art51ai_lid2_geldt v a = v ∧ art51aj_lid1_voldaan a m = (a && m) ∧ art51ac_lid5_magBenoemen a = a := by
  cases o <;> cases v <;> cases a <;> cases m <;> decide

/-! ## Art. 51al–51ao: de gemeenschappelijke rekenkamer -/

/-- Met wie het algemeen bestuur een gemeenschappelijke rekenkamer instelt (art. 51al). -/
@[artikel "51al"]
structure Rekenkamerdeelnemers where
  /-- Andere waterschappen. -/
  waterschappen : Nat
  provincies : Nat := 0
  gemeenten : Nat := 0
  deriving DecidableEq, Repr

/-- De deelnemers als partijen bij een gemeenschappelijke regeling: het eigen waterschap telt mee. -/
@[artikel "51al"]
def Rekenkamerdeelnemers.alsRegeling (d : Rekenkamerdeelnemers) : WetGemeenschappelijkeRegelingen.Deelnemers :=
  { gemeenten := d.gemeenten, provincies := d.provincies, waterschappen := d.waterschappen + 1 }

/-- Art. 51al: "In afwijking van artikel 51aa": met minstens één andere deelnemer hoeft er geen eigen rekenkamer te zijn. -/
@[artikel "51al"]
def Rekenkamerdeelnemers.mogelijk (d : Rekenkamerdeelnemers) : Bool := d.alsRegeling.hoofdstuk.isSome

/-- Het hoofdstuk van de Wet gemeenschappelijke regelingen dat art. 51al noemt: III (art. 50) met alleen waterschappen, en anders IV (art. 51 en 52). -/
@[artikel "51al"]
def Rekenkamerdeelnemers.genoemdHoofdstuk (d : Rekenkamerdeelnemers) : WetGemeenschappelijkeRegelingen.Hoofdstuk := if d.gemeenten == 0 && d.provincies == 0 then .waterschappen else .gemeentenProvincies

/-- **Voor een rekenkamer met een gemeente of provincie noemt art. 51al het verkeerde hoofdstuk**, zoals ook de Gemeentewet en de Provinciewet doen: art. 51 en 52 gaan over gemeenten en provincies zonder waterschap. Met alleen waterschappen klopt het. -/
@[verkeerdeVerwijzing in "51al", staat WetGemeenschappelijkeRegelingen "51" en WetGemeenschappelijkeRegelingen "52", bedoeld WetGemeenschappelijkeRegelingen "61" en WetGemeenschappelijkeRegelingen "73" en WetGemeenschappelijkeRegelingen "83"]
theorem art51al_verkeerdHoofdstuk (w p g : Nat) (h : 0 < p + g) : (Rekenkamerdeelnemers.mk w p g).alsRegeling.hoofdstuk ≠ some (Rekenkamerdeelnemers.mk w p g).genoemdHoofdstuk ∧ (Rekenkamerdeelnemers.mk 1 0 0).alsRegeling.hoofdstuk = some (Rekenkamerdeelnemers.mk 1 0 0).genoemdHoofdstuk ∧
    (Rekenkamerdeelnemers.mk 0 0 0).mogelijk = false ∧ (Rekenkamerdeelnemers.mk 1 0 0).mogelijk = true ∧ (Rekenkamerdeelnemers.mk 0 1 0).mogelijk = true ∧ (Rekenkamerdeelnemers.mk 0 0 1).mogelijk = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  rcases p with _ | p <;> rcases g with _ | g
  · exact absurd h (by decide)
  all_goals simp [Rekenkamerdeelnemers.alsRegeling, Rekenkamerdeelnemers.genoemdHoofdstuk, WetGemeenschappelijkeRegelingen.Deelnemers.hoofdstuk]

/-- Art. 51al, slot: de artikelen van de Wet gemeenschappelijke regelingen die niet gelden, met de leden. Een lege lijst is het hele artikel. -/
@[artikel "51al"]
def art51al_nietVanToepassing : List (String × List Nat) :=
  [("10", [2, 3]), ("10a", []), ("11", []), ("15", []), ("16", []), ("17", []), ("20", [3]), ("21", []), ("22", []), ("23", []), ("30", []), ("54", [])]

/-- **Een gemeenschappelijke rekenkamer van waterschappen moet een regeling hebben met inspraak en een evaluatie, die van gemeenten niet.** Art. 51al zondert art. 10 lid 5–8 en art. 11a niet uit, art. 81l Gemeentewet wel. Verder zijn de lijsten gelijk: ook
hier staat art. 30, over gemeenten, en niet art. 50b, dat voor waterschappen geldt. -/
@[verkeerdeVerwijzing in "51al", staat WetGemeenschappelijkeRegelingen "30", bedoeld WetGemeenschappelijkeRegelingen "50b"]
theorem art51al_naastGemeentewet : art51al_nietVanToepassing.filter (!Gemeentewet.art81l_nietVanToepassing.contains ·) = [("10", [2, 3])] ∧ Gemeentewet.art81l_nietVanToepassing.filter (!art51al_nietVanToepassing.contains ·) = [("10", [2, 3, 5, 6, 7, 8]), ("11a", [])] ∧
    art51al_nietVanToepassing.any (·.1 == "30") = true ∧ art51al_nietVanToepassing.any (·.1 == "50b") = false := by decide

/-- Art. 51am: welke artikelen van § 1 voor de gemeenschappelijke rekenkamer gelden. `none`: het hele artikel; `some l`: alleen die leden. Art. 51ag volgt uit lid 2. -/
@[artikel "51am" 1, artikel "51am" 2]
def art51am_vanToepassing : List (String × Option (List Nat)) :=
  [("51ab", none), ("51ac", none), ("51ad", none), ("51ae", none), ("51af", none), ("51ag", none), ("51ah", none), ("51ai", none), ("51aj", some [1, 3, 4])]

/-- Art. 51am lid 1: in welke artikelen "het algemeen bestuur" als alle deelnemers samen wordt gelezen. -/
@[artikel "51am" 1]
def art51am_gezamenlijk : List (String × Option Nat) := [("51ab", none), ("51ac", none), ("51ad", none), ("51ai", some 2), ("51aj", some 1)]

/-- Art. 51ao: wat de regeling zelf moet bevatten: het aannemen van ambtenaren (a) en de vergoeding (b). -/
@[artikel "51ao"]
def art51ao_inRegeling : List (String × Option Nat) := [("51aj", some 2), ("51ak", none)]

/-- **De regeling vult precies aan wat art. 51am overslaat**: art. 51aj lid 2 en 51ak. En alles wat gezamenlijk gebeurt, geldt ook. -/
theorem art51ao_vultAan : art51ao_inRegeling.all (fun r => !art51am_vanToepassing.any fun v => v.1 == r.1 && v.2.all (fun l => r.2.any l.contains)) = true ∧ ("51ak", none) ∉ art51am_vanToepassing ∧
    art51am_gezamenlijk.all (fun r => art51am_vanToepassing.any (·.1 == r.1)) = true ∧ art51am_vanToepassing.map (·.1) = ["51ab", "51ac", "51ad", "51ae", "51af", "51ag", "51ah", "51ai", "51aj"] ∧ ("51aj", some [1, 3, 4]) ∈ art51am_vanToepassing := by decide

end Wetgeving.Waterschapswet
