import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H04a.Rekenkamer
import Wetgeving.Rijk.Provinciewet.H03.Vergadering

/-!
# Provinciewet, hoofdstuk IVA: de rekenkamer (art. 79a–79o)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De onverenigbare betrekkingen (art. 79f), de eed (79g), de verboden handelingen (79h) en de openbaarheid van functies (79e) staan in `H02/Samenstelling.lean`.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 79a–79c: instelling en benoeming -/

/-- Art. 79a–79c en 79i lid 1: is de rekenkamer goed ingericht? Zij moet er zijn, met een reglement voor haar werk. Met één lid is een plaatsvervanger verplicht; met meer leden een voorzitter en regels over
vergaderen. -/
@[artikel "79a", artikel "79b", artikel "79c" 2, artikel "79c" 3, artikel "79i" 1]
def rekenkamerInOrde (r : Gemeentewet.Rekenkamer) : Bool :=
  r.reglementWerkzaamheden && match r.leden with
    | 0 => false
    | 1 => decide (1 ≤ r.plaatsvervangers)
    | _ => r.voorzitter && r.reglementVergaderingen

/-- Art. 79c lid 1 en 4, 79r lid 1 en 79x lid 2: de eerste dag waarop een benoeming voor zes jaar niet meer geldt. -/
@[artikel "79c" 1, artikel "79c" 4, artikel "79r" 1, artikel "79x" 2]
def benoemingEindigt (ingang : Dag) : Dag := Kalender.jarenLater ingang 6

/-- Art. 79c lid 5: provinciale staten overleggen met de rekenkamer vóór elke (her)benoeming. -/
@[artikel "79c" 5]
def art79c_lid5_magBenoemen (overlegGevoerd : Bool) : Bool := overlegGevoerd

/-- Art. 79c lid 6 en 7: moeten of kunnen provinciale staten een rekenkamerlid om deze reden ontslaan? -/
@[artikel "79c" 6, artikel "79c" 7]
def ontslagRekenkamer : Gemeentewet.Ontslagreden → Gemeentewet.Ontslagregel
  | .eigenVerzoek | .onverenigbareFunctie | .misdrijf | .insolventie | .vertrouwenGeschaad => .moet
  | .blijvendOngeschikt | .verbodenHandeling => .kan
  | .schuldsanering => .geenReden

/-- Art. 79r lid 3, 79y lid 2 en 79z lid 3: hetzelfde voor de ombudsman en leden van een ombudscommissie. -/
@[artikel "79r" 3, artikel "79y" 2, artikel "79z" 3]
def ontslagOmbudsman : Gemeentewet.Ontslagreden → Gemeentewet.Ontslagregel
  | .verbodenHandeling => .geenReden
  | .eigenVerzoek | .onverenigbareFunctie | .misdrijf | .insolventie | .schuldsanering | .vertrouwenGeschaad | .blijvendOngeschikt => .moet

/-- De letters in het zesde en zevende lid van art. 79c: in de Provinciewet staan de redenen er zonder letter. -/
@[artikel "79c" 6, artikel "79c" 7]
def art79c_letters : List Char := []

/-- Art. 79d lid 2: de redenen die geen vermoeden kunnen dragen: "op gronden vermeld in artikel 79c, zesde lid, onder a, en zevende lid, onder a". -/
@[artikel "79d" 2]
def art79d_lid2_verwijzing : List (Nat × Char) := [(6, 'a'), (7, 'a')]

/-- **Art. 79d verwijst naar letters die er niet staan.** Gelezen als de eerste reden van elk lid zijn het het eigen verzoek en de blijvende ongeschiktheid. -/
theorem art79d_zonderLetters : art79d_lid2_verwijzing.all (fun v => art79c_letters.contains v.2) = false := by decide

/-- Art. 79d lid 1 en 2: non-activiteit van een rekenkamerlid: verplicht bij voorlopige hechtenis en nog niet onherroepelijke uitspraken; mogelijk bij een gerechtelijk onderzoek of een ernstig vermoeden van een
reden voor ontslag, behalve het eigen verzoek en ongeschiktheid. -/
@[artikel "79d" 1, artikel "79d" 2]
def nonactiviteitRekenkamer : Gemeentewet.Nonactiviteitsreden → Gemeentewet.Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie => .moet
  | .schuldsanering => .geenReden
  | .gerechtelijkOnderzoek => .kan
  | .ernstigVermoeden van => if van == .eigenVerzoek || van == .blijvendOngeschikt || ontslagRekenkamer van == .geenReden then .geenReden else .kan

/-- Art. 79r lid 4: non-activiteit van de ombudsman: alleen de verplichte gevallen, ook bij schuldsanering. -/
@[artikel "79r" 4]
def nonactiviteitOmbudsman : Gemeentewet.Nonactiviteitsreden → Gemeentewet.Ontslagregel
  | .voorlopigeHechtenis | .misdrijf | .insolventie | .schuldsanering => .moet
  | .gerechtelijkOnderzoek | .ernstigVermoeden _ => .geenReden

/-- Art. 79d lid 3: duurt de non-activiteit op deze dag nog? Zij eindigt als de grond vervalt; bij lid 2 na zes maanden, telkens met ten hoogste drie maanden te verlengen. -/
@[artikel "79d" 3]
def nonactiviteitGeldt (n : Gemeentewet.Nonactiviteit) (dag : Dag) : Bool :=
  decide (n.begin_ ≤ dag) && n.grondVervallen.all (fun d => decide (dag < d)) && match nonactiviteitRekenkamer n.reden with
    | .moet => true
    | .kan => decide (dag ≤ Kalender.maandenLater n.begin_ (6 + (n.verlengingen.map (min 3)).sum))
    | .geenReden => false

/-! ## Art. 79i–79k: werkwijze -/

/-- Art. 79i lid 2: het reglement gaat "ter kennisneming" naar provinciale staten; hun instemming is niet nodig. -/
@[artikel "79i" 2]
def art79i_lid2_geldt (vastgesteldDoorRekenkamer _statenAkkoord : Bool) : Bool := vastgesteldDoorRekenkamer

/-- Art. 79j lid 1: provinciale staten geven na overleg de nodige middelen. -/
@[artikel "79j" 1]
def art79j_lid1_voldaan (overleg nodigeMiddelen : Bool) : Bool := overleg && nodigeMiddelen

/-- Art. 79j lid 2: wie de ambtenaar van de rekenkamer aanneemt: gedeputeerde staten, maar provinciale staten als hij op de griffie werkt. -/
@[artikel "79j" 2]
def art79j_lid2_besluit (werktOpGriffie : Bool) : Orgaan := if werktOpGriffie then .staten else .gedeputeerdeStaten

/-- Art. 79j lid 3: wie voor de rekenkamer werkt, werkt niet voor een ander orgaan van de provincie, behalve op de griffie. -/
@[artikel "79j" 3]
def art79j_lid3_toegestaan : Gemeentewet.AnderWerk → Bool
  | .geen | .griffie => true
  | .anderOrgaan => false

/-- Wie ernaast op de griffie werkt, wordt nooit door gedeputeerde staten aangenomen. -/
theorem art79j_griffie (w : Gemeentewet.AnderWerk) (h : art79j_lid3_toegestaan w = true) : art79j_lid2_besluit (w == .griffie) = .gedeputeerdeStaten ↔ w = .geen := by
  cases w <;> simp_all [art79j_lid2_besluit, art79j_lid3_toegestaan]

/-- Art. 79j lid 4 en 79u lid 4: over het werk voor de rekenkamer of de ombudsman legt de ambtenaar alleen aan hen verantwoording af. -/
@[artikel "79j" 4, artikel "79u" 4]
def verantwoordingOverWerk (voorOmbudsman : Bool) : Gemeentewet.Verantwoordingsplaats := if voorOmbudsman then .ombudsman else .rekenkamer

/-- Art. 79k en 79w: de vergoeding staat in een verordening van provinciale staten. -/
@[artikel "79k", artikel "79w"]
def vergoedingInVerordening (vastgesteldDoor : Orgaan) (bijVerordening : Bool) : Bool := bijVerordening && vastgesteldDoor == .staten

/-- Een besluit van gedeputeerde staten over de vergoeding volstaat niet, en een besluit van provinciale staten dat geen verordening is ook niet. -/
theorem vergoeding_alleenStaten (o : Orgaan) (v : Bool) : vergoedingInVerordening o v = true ↔ o = .staten ∧ v = true := by cases o <;> cases v <;> decide

/-! ## Art. 79l–79o: de gemeenschappelijke rekenkamer -/

/-- Met wie provinciale staten een gemeenschappelijke rekenkamer instellen (art. 79l). -/
@[artikel "79l"]
structure Rekenkamerdeelnemers where
  /-- Andere provincies. -/
  provincies : Nat
  gemeenten : Nat := 0
  waterschappen : Nat := 0
  deriving DecidableEq, Repr

/-- De deelnemers als partijen bij een gemeenschappelijke regeling: de eigen provincie telt mee. -/
@[artikel "79l"]
def Rekenkamerdeelnemers.alsRegeling (d : Rekenkamerdeelnemers) : WetGemeenschappelijkeRegelingen.Deelnemers :=
  { gemeenten := d.gemeenten, provincies := d.provincies + 1, waterschappen := d.waterschappen }

/-- Art. 79l: "In afwijking van artikel 79a": er is minstens één andere deelnemer; dan hoeft er geen eigen rekenkamer te zijn. -/
@[artikel "79l"]
def Rekenkamerdeelnemers.mogelijk (d : Rekenkamerdeelnemers) : Bool := d.alsRegeling.hoofdstuk.isSome

/-- **Eén andere provincie, gemeente of waterschap is genoeg.** Dat volgt uit art. 40, 51, 73 en 83 Wet gemeenschappelijke regelingen. -/
theorem Rekenkamerdeelnemers.mogelijk_iff (d : Rekenkamerdeelnemers) : d.mogelijk = true ↔ 1 ≤ d.provincies + d.gemeenten + d.waterschappen := by
  unfold mogelijk alsRegeling WetGemeenschappelijkeRegelingen.Deelnemers.hoofdstuk
  by_cases hp : 0 < d.provincies <;> by_cases hw : 0 < d.waterschappen <;> by_cases hg : 0 < d.gemeenten <;> simp_all <;> omega

/-- Het hoofdstuk van de Wet gemeenschappelijke regelingen dat art. 79l noemt: II (art. 40 en 41) voor alleen provincies, en anders IV (art. 51 en 52), ook als er een waterschap meedoet. -/
@[artikel "79l"]
def Rekenkamerdeelnemers.genoemdHoofdstuk (d : Rekenkamerdeelnemers) : WetGemeenschappelijkeRegelingen.Hoofdstuk :=
  if d.gemeenten == 0 && d.waterschappen == 0 then .provincies else .gemeentenProvincies

/-- **Voor een rekenkamer samen met een waterschap noemt art. 79l het verkeerde hoofdstuk**, net als art. 81l Gemeentewet: art. 51 en 52 gaan over gemeenten en provincies, regelingen met een waterschap staan in art. 73 en 83. -/
@[verkeerdeVerwijzing in "79l", staat WetGemeenschappelijkeRegelingen "51" en WetGemeenschappelijkeRegelingen "52", bedoeld WetGemeenschappelijkeRegelingen "73" en WetGemeenschappelijkeRegelingen "83"]
theorem art79l_waterschap (p g w : Nat) (hw : 0 < w) : (Rekenkamerdeelnemers.mk p g w).alsRegeling.hoofdstuk ≠ some (Rekenkamerdeelnemers.mk p g w).genoemdHoofdstuk ∧
    (Rekenkamerdeelnemers.mk 1 0 0).alsRegeling.hoofdstuk = some (Rekenkamerdeelnemers.mk 1 0 0).genoemdHoofdstuk ∧
    (Rekenkamerdeelnemers.mk 0 1 0).alsRegeling.hoofdstuk = some (Rekenkamerdeelnemers.mk 0 1 0).genoemdHoofdstuk := by
  refine ⟨?_, by decide, by decide⟩
  have hw' : w ≠ 0 := by omega
  by_cases hg : 0 < g <;> simp [Rekenkamerdeelnemers.alsRegeling, Rekenkamerdeelnemers.genoemdHoofdstuk, WetGemeenschappelijkeRegelingen.Deelnemers.hoofdstuk, hg, hw, hw']

/-- Art. 79l, slot: de artikelen van de Wet gemeenschappelijke regelingen die niet gelden, met de leden. Een lege lijst is het hele artikel. -/
@[artikel "79l"]
def art79l_nietVanToepassing : List (String × List Nat) :=
  [("10", [2, 3, 5, 6, 7, 8]), ("10a", []), ("11", []), ("11a", []), ("15", []), ("16", []), ("17", []), ("20", [3]), ("21", []), ("22", []), ("23", []), ("43", []), ("54", [])]

/-- **De Gemeentewet zondert art. 30 uit waar de Provinciewet art. 43 noemt**: over de overdracht van bevoegdheden gaat voor gemeenten art. 30 en voor provincies art. 43. Verder zijn de lijsten gelijk. -/
theorem art79l_naastGemeentewet : art79l_nietVanToepassing.filter (!Gemeentewet.art81l_nietVanToepassing.contains ·) = [("43", [])] ∧
    Gemeentewet.art81l_nietVanToepassing.filter (!art79l_nietVanToepassing.contains ·) = [("30", [])] := by decide

/-- Art. 79m lid 1 en 2: welke artikelen van paragraaf 1 voor de gemeenschappelijke rekenkamer gelden. `none`: het hele artikel; `some l`: alleen die leden. -/
@[artikel "79m" 1, artikel "79m" 2]
def art79m_vanToepassing : List (String × Option (List Nat)) :=
  [("79b", none), ("79c", none), ("79d", none), ("79e", none), ("79f", none), ("79g", none), ("79h", none), ("79i", none), ("79j", some [1, 3, 4])]

/-- Art. 79m lid 1: in welke artikelen "provinciale staten" als alle deelnemers samen wordt gelezen. -/
@[artikel "79m" 1]
def art79m_gezamenlijk : List (String × Option Nat) := [("79b", none), ("79c", none), ("79d", none), ("79i", some 2), ("79j", some 1)]

/-- Art. 79o: wat de regeling zelf moet bevatten: de aanstelling van ambtenaren (a) en de vergoeding (b). -/
@[artikel "79o"]
def art79o_inRegeling : List (String × Option Nat) := [("79j", some 2), ("79k", none)]

/-- **De regeling vult precies aan wat art. 79m overslaat**: art. 79j lid 2 en 79k. En alles wat gezamenlijk gebeurt, geldt ook. -/
theorem art79o_vultAan : art79o_inRegeling.all (fun r => !art79m_vanToepassing.any fun v => v.1 == r.1 && v.2.all (fun l => r.2.any l.contains)) = true ∧
    ("79k", none) ∉ art79m_vanToepassing ∧ art79m_gezamenlijk.all (fun r => art79m_vanToepassing.any (·.1 == r.1)) = true ∧
    art79m_vanToepassing.map (·.1) = ["79b", "79c", "79d", "79e", "79f", "79g", "79h", "79i", "79j"] ∧ ("79j", some [1, 3, 4]) ∈ art79m_vanToepassing := by decide

/-- Een betrekking die art. 79n uitsluit bij een rekenkamer van provincies met gemeenten of waterschappen. "Deelnemend" is van een deelnemende gemeente of een deelnemend waterschap. -/
@[artikel "79n"]
inductive Art79n_Betrekking where
  /-- a en b: burgemeester of wethouder, van welke gemeente ook. -/
  | burgemeester | wethouder
  /-- c: lid van de raad of het algemeen bestuur. -/
  | volksvertegenwoordiger (deelnemend : Bool)
  /-- d. -/
  | ambtenaar (deelnemend : Bool)
  /-- e: rijksambtenaar met toezicht op de gemeente of het waterschap. -/
  | ambtenaarToezicht (deelnemend : Bool)
  /-- f: wettelijk adviseur. -/
  | wettelijkAdviseur (deelnemend : Bool)
  deriving DecidableEq, Repr

@[inherit_doc Art79n_Betrekking, artikel "79n"]
def Art79n_Betrekking.onverenigbaar (metGemeenteOfWaterschap : Bool) : Art79n_Betrekking → Bool
  | .burgemeester | .wethouder => metGemeenteOfWaterschap
  | .volksvertegenwoordiger d | .ambtenaar d | .ambtenaarToezicht d | .wettelijkAdviseur d => metGemeenteOfWaterschap && d

/-- **Een burgemeester van buiten de provincie mag in de rekenkamer van de provincie, maar niet in die van provincie en gemeente samen.** Alleen de eerste twee gelden ongeacht de gemeente. -/
theorem art79n_burgemeester (m d : Bool) : onverenigbaar .rekenkamerlid (.burgemeester false) = false ∧ onverenigbaar .rekenkamerlid (.wethouder false) = false ∧
    [Art79n_Betrekking.burgemeester, .wethouder].map (·.onverenigbaar m) = [m, m] ∧
    [Art79n_Betrekking.volksvertegenwoordiger d, .ambtenaar d, .ambtenaarToezicht d, .wettelijkAdviseur d].map (·.onverenigbaar m) = [m && d, m && d, m && d, m && d] := by cases m <;> cases d <;> decide

end Wetgeving.Provinciewet
