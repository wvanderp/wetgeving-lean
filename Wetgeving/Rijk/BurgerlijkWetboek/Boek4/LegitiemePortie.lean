import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.AndereWettelijkeRechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Versterf

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 3: hoe groot de legitieme portie is (art. 4:63–4:78)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een kind kan altijd de helft van zijn deel in geld opeisen, wat er ook in het testament staat. Hoe het die vordering geldend maakt
(art. 4:79–4:92), staat in `LegitiemeVordering.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wie legitimaris is en voor welk deel (art. 4:63 en 4:64) -/

/-- Een mogelijke legitimaris (art. 4:63). -/
@[artikel "4:63" 1, artikel "4:63" 2, artikel "4:63" 3]
structure Legitimaris where
  /-- Een afstammeling die de wet als erfgenaam roept. -/
  afstammeling : Bool
  /-- `none`: uit eigen hoofde geroepen; anders waarom degene wegviel wiens plaats hij vervult. -/
  plaatsvervullingVoor : Option Wegvalgrond := none
  verworpen : Bool := false
  /-- Bij de verwerping verklaarde hij tevens dat hij zijn legitieme wil. -/
  bijVerwerpingVoorbehouden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:63 lid 2 en 3: heeft hij recht op een legitieme portie? Plaatsvervulling telt alleen voor wie niet meer bestaat of onwaardig is. -/
@[artikel "4:63" 1, artikel "4:63" 2, artikel "4:63" 3]
def Legitimaris.heeftRecht (l : Legitimaris) : Bool :=
  l.afstammeling && l.plaatsvervullingVoor.all (fun g => g == .bestaatNietMeer || g == .onwaardig) && (!l.verworpen || l.bijVerwerpingVoorbehouden)

/-- **Is de zoon onterfd, dan erven zijn kinderen wel in zijn plaats, maar een legitieme portie hebben zij niet**: die heeft de zoon zelf. Was hij overleden, dan gaat ook de legitieme naar hen over. -/
theorem art4_63_kleinkind : (Stamtak.tak "zoon" (some .onterfd) [.tak "kleinkind" none []]).erft 1 = true ∧ ({ afstammeling := true, plaatsvervullingVoor := some .onterfd } : Legitimaris).heeftRecht = false ∧
    ({ afstammeling := true, plaatsvervullingVoor := some .bestaatNietMeer } : Legitimaris).heeftRecht = true := by decide +kernel

/-- **Wie verwerpt zonder iets te zeggen, verliest ook zijn legitieme.** Een ouder of echtgenoot heeft er nooit recht op. -/
theorem art4_63_verwerpen (o : Option Wegvalgrond) (b : Bool) : ({ afstammeling := true, verworpen := true } : Legitimaris).heeftRecht = false ∧
    ({ afstammeling := true, verworpen := true, bijVerwerpingVoorbehouden := true } : Legitimaris).heeftRecht = true ∧ (Legitimaris.mk false o b b).heeftRecht = false := by
  refine ⟨by decide, by decide, by simp [Legitimaris.heeftRecht]⟩

/-- Art. 4:64 lid 1: het aantal achtergelaten personen van art. 4:10 lid 1 onder a. Een vooroverleden kind met legitimarissen als afstammeling telt als één (lid 2). -/
@[artikel "4:64" 1, artikel "4:64" 2]
def art4_64_aantal (echtgenoot : Bool) (levendeKinderen overledenKinderenMetAfstammelingen : Nat) : Nat := (if echtgenoot then 1 else 0) + levendeKinderen + overledenKinderenMetAfstammelingen

/-- Art. 4:64 lid 1: de legitieme portie van een kind: de helft van de berekeningswaarde, gedeeld door dat aantal. -/
@[artikel "4:64" 1]
def art4_64_portie (waarde aantal : Nat) : Nat := waarde / 2 / aantal

/-- Art. 4:64 lid 2: het deel van een kleinkind in de portie van zijn overleden ouder. -/
@[artikel "4:64" 2]
def art4_64_kleinkind (waarde aantal kleinkinderenInStaak : Nat) : Nat := art4_64_portie waarde aantal / kleinkinderenInStaak

/-- **Bij een weduwe en twee kinderen is de legitieme een zesde.** Van € 360.000 kan een onterfde dochter € 60.000 vragen; is zij overleden, dan haar twee kinderen ieder € 30.000. -/
theorem art4_64_zesde : art4_64_portie 360000 (art4_64_aantal true 2 0) = 60000 ∧ art4_64_kleinkind 360000 (art4_64_aantal true 1 1) 2 = 30000 := by decide

/-- **De legitieme porties van alle kinderen samen zijn nooit meer dan de helft**, zodat de erflater over de andere helft altijd vrij kan beschikken. -/
theorem art4_64_helftVrij (w k d : Nat) (e : Bool) : (k + d) * art4_64_portie w (art4_64_aantal e k d) ≤ w / 2 := by
  have h : k + d ≤ art4_64_aantal e k d := by cases e <;> simp [art4_64_aantal] <;> omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le _ _)

/-! ## Giften (art. 4:66–4:69) -/

/-- Hoe een gift in elkaar zit, voor de waardering (art. 4:66). -/
@[artikel "4:66" 1, artikel "4:66" 2, artikel "4:66" 3]
inductive Giftvorm where
  /-- Een gewone gift, met de waarde op het tijdstip van de prestatie. -/
  | gewoon (bijPrestatie : Nat)
  /-- Lid 2: het genot voorbehouden tot het overlijden, of een voordeel dat pas daarna ten volle wordt genoten; de waarde na het overlijden. -/
  | genotNaOverlijden (naOverlijden : Nat)
  /-- Lid 2: beloofd maar bij het overlijden nog niet verricht; `uitNalatenschap`: tot waar de nalatenschap toereikend is. -/
  | nietVerricht (naOverlijden uitNalatenschap : Nat)
  /-- Lid 2: aanwijzing als begunstigde bij een sommenverzekering; de waarde volgens art. 7:188 lid 2 en 3 (`Begunstiging.waardeGift`). -/
  | verzekering (volgens7_188 : Nat)
  /-- Lid 3: een goed tegen een recht dat aan het leven van de erflater hangt, zoals een lijfrente. `genotVanGoed`: het deel van de tegenprestatie dat bestond in genot van dat goed zelf. -/
  | tegenRechtOpLeven (goed tegenprestatie genotVanGoed : Nat)
  deriving DecidableEq, Repr

/-- Art. 4:66: de waarde van een gift. Dat de erflater had kunnen herroepen, telt niet. -/
@[artikel "4:66" 1, artikel "4:66" 2, artikel "4:66" 3]
def Giftvorm.waarde : Giftvorm → Nat
  | .gewoon w | .genotNaOverlijden w | .verzekering w => w
  | .nietVerricht w u => min w u
  | .tegenRechtOpLeven g t v => g - (t - v)

/-- **Wie het huis aan een kind geeft maar er zelf blijft wonen, geeft de waarde bij zijn dood weg.** Verkoopt hij het voor een woonrecht, dan telt dat woonrecht niet als tegenprestatie; een maandelijkse uitkering wel. -/
theorem art4_66_woonrecht : (Giftvorm.tegenRechtOpLeven 300000 120000 120000).waarde = 300000 ∧ (Giftvorm.tegenRechtOpLeven 300000 120000 0).waarde = 180000 ∧
    (Giftvorm.genotNaOverlijden 400000).waarde = 400000 ∧ (Giftvorm.nietVerricht 10000 4000).waarde = 4000 := by decide

/-- Een gift van de erflater, met wat art. 4:7, 4:67, 4:68 en 4:69 ervan willen weten. -/
@[artikel "4:67", artikel "4:68", artikel "4:69" 1, artikel "4:69" 2]
structure Gift where
  vorm : Giftvorm
  /-- De dag van de prestatie. -/
  prestatie : Dag
  /-- Art. 4:67 onder a: kennelijk gedaan en aanvaard met het vooruitzicht dat legitimarissen worden benadeeld. -/
  kennelijkBenadelend : Bool := false
  /-- Onder b: altijd herroepbaar geweest, of bij de gift voor inkorting vatbaar verklaard. -/
  herroepbaarOfInkortbaar : Bool := false
  /-- Onder d: aan een afstammeling die zelf legitimaris is, of van wie een afstammeling dat is. -/
  aanLegitimaireTak : Bool := false
  /-- Art. 4:68: aan de echtgenoot, zonder verrijking door de gemeenschap of een verrekenbeding. -/
  echtgenootNietVerrijkt : Bool := false
  /-- Art. 4:69 lid 1: passend uit een morele onderhoudsplicht, of gebruikelijk en niet bovenmatig. -/
  moreelOfGebruikelijk : Bool := false
  /-- Art. 4:7 lid 1 onder i: zij geldt als legaat (art. 4:126). -/
  alsLegaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:67 onder c: is het een voordeel dat pas na het overlijden ten volle wordt genoten? -/
@[artikel "4:67"]
def Giftvorm.naDeDood : Giftvorm → Bool
  | .genotNaOverlijden _ | .verzekering _ => true
  | _ => false

/-- Art. 4:68 en 4:69: is het in deze afdeling een gift? De uitzondering voor gebruikelijke giften geldt niet voor giften die als legaat gelden (lid 2). -/
@[artikel "4:68", artikel "4:69" 1, artikel "4:69" 2]
def Gift.isGift (g : Gift) : Bool := !g.echtgenootNietVerrijkt && (!g.moreelOfGebruikelijk || g.alsLegaat)

/-- Art. 4:67: telt de gift mee bij de legitieme? -/
@[artikel "4:67"]
def Gift.inAanmerking (g : Gift) (overleden : Dag) : Bool :=
  g.isGift && (g.kennelijkBenadelend || g.herroepbaarOfInkortbaar || g.vorm.naDeDood || g.aanLegitimaireTak || decide (overleden ≤ jarenLater g.prestatie 5))

/-- **Een gift aan een vriend telt vijf jaar mee, een gift aan een kind altijd.** -/
theorem art4_67_vijfJaar : let g : Gift := { vorm := .gewoon 50000, prestatie := Datum.nr ⟨2020, 4, 1⟩ }
    g.inAanmerking (Datum.nr ⟨2025, 4, 1⟩) = true ∧ g.inAanmerking (Datum.nr ⟨2025, 4, 2⟩) = false ∧ { g with aanLegitimaireTak := true }.inAanmerking (Datum.nr ⟨2060, 1, 1⟩) = true := by decide +kernel

/-- **Verjaardagscadeaus tellen nooit mee, hoe kort voor het overlijden ook**, en een gift aan de echtgenoot met wie alles gemeenschappelijk was ook niet. Een cadeau dat pas na de dood wordt betaald telt wel. -/
theorem art4_69_verjaardag (g : Gift) (d : Dag) (h : g.moreelOfGebruikelijk = true) (hl : g.alsLegaat = false) : g.inAanmerking d = false ∧
    { g with echtgenootNietVerrijkt := true }.inAanmerking d = false ∧ { g with alsLegaat := true, echtgenootNietVerrijkt := false }.isGift = true := by
  simp [Gift.inAanmerking, Gift.isGift, h, hl]

/-! ## Waarover de portie wordt berekend (art. 4:65) -/

/-- Art. 4:65: de goederen, plus de giften die meetellen, min de schulden onder a, b, c en f. Giften die als legaat gelden blijven erbuiten: zij zitten nog in de goederen. -/
@[artikel "4:65"]
def Boedel.legitimaireMassa (b : Boedel) (giften : List Gift) (overleden : Dag) : Nat :=
  b.goederen + ((giften.filter fun g => g.inAanmerking overleden && !g.alsLegaat).map (·.vorm.waarde)).sum - b.schuldenVan [.vanErflater, .lijkbezorging, .vereffening, .wettelijkeRechten]

/-- **Alles vooraf weggeven helpt niet**: wie zijn vermogen van € 200.000 een jaar voor zijn dood aan een vriend schenkt, laat een lege boedel na, maar zijn enige kind kan € 100.000 vragen. Schulden gaan er wel af. -/
theorem art4_65_wegschenken : let g : Gift := { vorm := .gewoon 200000, prestatie := Datum.nr ⟨2025, 1, 1⟩ }
    art4_64_portie (Boedel.legitimaireMassa { goederen := 0 } [g] (Datum.nr ⟨2026, 1, 1⟩)) 1 = 100000 ∧
    Boedel.legitimaireMassa { goederen := 30000, schulden := [(.vanErflater, 10000), (.executele, 5000), (.legaat, 8000)] } [g] (Datum.nr ⟨2026, 1, 1⟩) = 220000 := by decide +kernel

/-- **Het loon van de executeur en de erfbelasting drukken de legitieme niet**, anders dan bij de som ineens van art. 4:37. -/
theorem art4_65_executeur (g n : Nat) (d : Dag) : Boedel.legitimaireMassa { goederen := g, schulden := [(.executele, n), (.belasting, n)] } [] d = g ∧
    Boedel.waardeVoorSommen { goederen := g, schulden := [(.executele, n), (.belasting, n)] } = g - (n + n) := by
  simp [Boedel.legitimaireMassa, Boedel.waardeVoorSommen, Boedel.na, Boedel.schuldenVan]

/-! ## Wat ervan afgaat (art. 4:70–4:76) -/

/-- Art. 4:70 lid 1 en 3: de giften aan de legitimaris zelf, en een uitkering uit een verzekering die de erflater uit een morele plicht sloot (geen pensioen). -/
@[artikel "4:70" 1, artikel "4:70" 3]
def art4_70_aftrek (giftenAanHem : List Gift) (verzekeringUitNatuurlijkeVerbintenis : Nat) (isPensioen : Bool) : Nat :=
  ((giftenAanHem.filter (·.isGift)).map (·.vorm.waarde)).sum + if isPensioen then 0 else verzekeringUitNatuurlijkeVerbintenis

/-- Art. 4:70 lid 2: giften aan een overleden of onwaardig kind gaan van de porties van zijn afstammelingen af, naar evenredigheid. -/
@[artikel "4:70" 2]
def art4_70_lid2 (giftAanOuder : Nat) (portiesVanStaak : List Nat) : List Nat := evenredig giftAanOuder portiesVanStaak

/-- **Een kind dat zijn deel al bij leven kreeg, kan niet nog eens de legitieme vragen**; kleinkinderen krijgen de gift aan hun overleden vader voor de voeten geworpen. Een pensioen telt niet mee. -/
theorem art4_70_alGekregen : art4_70_aftrek [{ vorm := .gewoon 60000, prestatie := 0 }] 0 false = 60000 ∧ art4_70_aftrek [] 40000 true = 0 ∧ art4_70_aftrek [] 40000 false = 40000 ∧
    art4_70_lid2 60000 [30000, 30000] = [30000, 30000] := by decide

/-- Wat de erflater een legitimaris naliet, met de bezwaren die verwerpen zonder nadeel mogelijk maken (art. 4:72–4:75). -/
@[artikel "4:72", artikel "4:73" 1, artikel "4:73" 2, artikel "4:74" 1, artikel "4:75" 1]
inductive Nagelaten where
  /-- Een erfdeel. `bezwaard`: onder een voorwaarde, last of bewind; `lastigeLegaten`: met legaten te zijnen laste die tot iets anders verplichten dan geld of goederen van de nalatenschap. -/
  | erfdeel (bezwaard lastigeLegaten : Bool)
  /-- Een legaat van een geldsom of van goederen die geen vordering zijn. Met bezwaren a (voorwaarde, last, bewind), b (sublegaten anders dan geld), c (te laat opeisbaar), d (te kleine erfdelen van de belasten), en `geenOpschorting`: art. 4:125 lid 2 is hem ontzegd (lid 2). -/
  | legaat (a b c d geenOpschorting : Bool)
  /-- Een ander legaat, bijvoorbeeld een vruchtgebruik of een vordering. -/
  | anderLegaat
  /-- Geld in termijnen; `grondVermeld`: het testament zegt dat anders het voortzetten van een beroep of bedrijf ernstig wordt bemoeilijkt. -/
  | termijnen (grondVermeld : Bool)
  /-- Onder bewind op een vermelde grond: ongeschikt of onmachtig tot beheer, of de schuldeisers zouden het krijgen. -/
  | bewindMetGrond
  deriving DecidableEq, Repr

/-- Art. 4:72–4:75: kan hij verwerpen zonder dat de waarde van zijn legitieme afgaat? -/
@[artikel "4:72", artikel "4:73" 1, artikel "4:73" 2, artikel "4:74" 1, artikel "4:75" 1]
def Nagelaten.vrijTeVerwerpen : Nagelaten → Bool
  | .erfdeel bezwaard lastig => bezwaard || lastig
  | .legaat a b c d e => a || b || c || d || e
  | .anderLegaat => true
  | .termijnen grond => !grond
  | .bewindMetGrond => false

/-- Moet de vrije verwerping binnen drie maanden? Bij een ander legaat noemt de wet geen termijn. -/
@[artikel "4:72", artikel "4:73" 1]
def Nagelaten.termijnGeldt : Nagelaten → Bool
  | .anderLegaat => false
  | _ => true

/-- Art. 4:71–4:75: wat er van de legitieme afgaat. `verworpen`: de dag van verwerping; `none` als hij aanvaardt en het dus krijgt (art. 4:71). `verlengdTot`: de kantonrechter verlengde de termijn, ook achteraf (art. 4:77). -/
@[artikel "4:71", artikel "4:72", artikel "4:73" 1, artikel "4:73" 2, artikel "4:74" 1, artikel "4:75" 1, artikel "4:77"]
def Nagelaten.aftrek (n : Nagelaten) (waarde : Nat) (overleden : Dag) (verworpen : Option Dag) (verlengdTot : Option Dag := none) : Nat := match verworpen with
  | none => waarde
  | some d => if n.vrijTeVerwerpen && (!n.termijnGeldt || (verlengdTot.or (AlgemeneTermijnenwet.einddag overleden (.maanden 3))).any (d ≤ ·)) then 0 else waarde

/-- **Een kind dat een gewoon erfdeel weigert om geld te kunnen eisen, krijgt minder of niets; zit er een bewind op, dan mag het binnen drie maanden wel.** Een maand te laat kan alleen de kantonrechter nog helpen. -/
theorem art4_72_bewind : let d := Datum.nr ⟨2026, 1, 12⟩
    (Nagelaten.erfdeel false false).aftrek 80000 d (some (Datum.nr ⟨2026, 2, 1⟩)) = 80000 ∧ (Nagelaten.erfdeel true false).aftrek 80000 d (some (Datum.nr ⟨2026, 4, 13⟩)) = 0 ∧
    (Nagelaten.erfdeel true false).aftrek 80000 d (some (Datum.nr ⟨2026, 5, 13⟩)) = 80000 ∧ (Nagelaten.erfdeel true false).aftrek 80000 d (some (Datum.nr ⟨2026, 5, 13⟩)) (some (Datum.nr ⟨2026, 6, 1⟩)) = 0 := by decide +kernel

/-- **Eén zin in het testament maakt het verschil**: staat erbij waarom het bewind nodig is, dan helpt verwerpen niet meer. Wie aanvaardt, ziet altijd de waarde eraf gaan. -/
theorem art4_75_grond (w : Nat) (o : Dag) (v : Dag) (t : Option Dag) (n : Nagelaten) : Nagelaten.bewindMetGrond.aftrek w o (some v) t = w ∧ n.aftrek w o none t = w ∧ (Nagelaten.termijnen true).aftrek w o (some v) t = w := by
  simp [Nagelaten.aftrek, Nagelaten.vrijTeVerwerpen]

/-- Wie een vermelde grond moet bewijzen, en wat een foute grond oplevert (art. 4:74 lid 2 en 4:75 lid 2 en 3). -/
@[artikel "4:74" 2, artikel "4:75" 2, artikel "4:75" 3, artikel "4:75" 4]
inductive Grondoordeel where
  /-- Niet binnen drie maanden betwist. -/
  | nietBetwist
  /-- Wie de grond staande houdt, heeft haar bewezen; `teZwaar`: maar zij rechtvaardigt de regels of het tempo niet. -/
  | bewezen (teZwaar : Bool)
  | nietBewezen
  deriving DecidableEq, Repr

/-- Wat de legitimaris dan kan. -/
@[artikel "4:74" 2, artikel "4:75" 2, artikel "4:75" 3]
inductive Grondgevolg where
  | blijftZo
  /-- De rechter past de regels van het bewind of het tempo van betaling aan. -/
  | rechterWijzigt
  /-- Hij kan geld ineens verlangen. -/
  | geldIneens
  deriving DecidableEq, Repr

@[artikel "4:74" 2, artikel "4:75" 2, artikel "4:75" 3]
def Grondoordeel.gevolg : Grondoordeel → Grondgevolg
  | .nietBetwist | .bewezen false => .blijftZo
  | .bewezen true => .rechterWijzigt
  | .nietBewezen => .geldIneens

/-- **"Mijn zoon kan niet met geld omgaan" moeten de andere erfgenamen bewijzen, niet de zoon weerleggen.** Lukt dat niet, dan krijgt hij zijn legitieme in geld; zwijgt hij drie maanden, dan zit hij eraan vast. -/
theorem art4_75_bewijs : Grondoordeel.nietBewezen.gevolg = .geldIneens ∧ Grondoordeel.nietBetwist.gevolg = .blijftZo ∧ (Grondoordeel.bewezen true).gevolg = .rechterWijzigt := by decide

/-- Art. 4:75 lid 3 en 4: de laatste dag om aan de bewindvoerder te schrijven dat hij geld wil. Is een vermelde grond onjuist bevonden, dan een maand na de uitspraak; stond er bij een gift onder bewind geen grond in de akte, dan drie maanden na het overlijden. -/
@[artikel "4:75" 3, artikel "4:75" 4]
def art4_75_verklarenTot (uitspraakGewijsde : Option Dag) (overleden : Dag) : Option Dag := match uitspraakGewijsde with
  | some u => AlgemeneTermijnenwet.einddag u (.maanden 1)
  | none => AlgemeneTermijnenwet.einddag overleden (.maanden 3)

theorem art4_75_verklarenTot_voorbeeld : art4_75_verklarenTot (some (Datum.nr ⟨2026, 9, 1⟩)) (Datum.nr ⟨2025, 1, 13⟩) = some (Datum.nr ⟨2026, 10, 1⟩) ∧
    art4_75_verklarenTot none (Datum.nr ⟨2025, 1, 13⟩) = some (Datum.nr ⟨2025, 4, 14⟩) := by decide +kernel

/-- Art. 4:74 lid 3: gaat het termijnlegaat toch niet van de legitieme af? Als de gevraagde zekerheid er binnen de termijn niet kwam en hij het legaat alsnog verwerpt. -/
@[artikel "4:74" 3]
def art4_74_lid3_geenAftrek (bevolen gesteldBinnenTermijn alsnogVerworpen : Bool) : Bool := bevolen && !gesteldBinnenTermijn && alsnogVerworpen

/-- **Geen borg, geen termijnen**: stelt de broer die het bedrijf voortzet geen zekerheid, dan kan de zus alsnog haar geld ineens vragen. -/
theorem art4_74_zekerheid : art4_74_lid3_geenAftrek true false true = true ∧ art4_74_lid3_geenAftrek true true true = false ∧ art4_74_lid3_geenAftrek false false true = false := by decide

/-- Art. 4:75 lid 5 en 4:76: de waarde die bij de aftrek telt. Een bewind drukt haar alleen als de grond onjuist is verklaard en hij toch geen geld vraagt; het wettelijke vruchtgebruik drukt haar nooit. -/
@[artikel "4:75" 5, artikel "4:76"]
def aftrekwaarde (w : Goederenwaarde) (drukVanBewind : Nat) (grondOnjuist vraagtGeld : Bool) : Nat := w.erfrechtelijk - if grondOnjuist && !vraagtGeld then drukVanBewind else 0

/-- **Een erfdeel onder bewind telt voor de volle waarde**, en dat de weduwe er vruchtgebruik van heeft, maakt het ook niet minder waard. -/
theorem art4_76_volleWaarde (n l v b : Nat) (g : Bool) : aftrekwaarde ⟨n, l, v⟩ b false g = n ∧ aftrekwaarde ⟨n, l, v⟩ b true true = n ∧ aftrekwaarde ⟨n, l, v⟩ b true false = n - b := by
  simp [aftrekwaarde, Goederenwaarde.erfrechtelijk]

/-- Wat een legitimaris te vorderen heeft: de portie, min giften en erfrechtelijke verkrijgingen (art. 4:70–4:76 en 4:80 lid 1). -/
@[artikel "4:70" 1, artikel "4:71", artikel "4:80" 1]
def legitiemeVordering (portie giften erfrechtelijk : Nat) : Nat := portie - giften - erfrechtelijk

/-- **De helft van het erfdeel nalaten is precies genoeg om een vordering te voorkomen.** -/
theorem legitiemeVordering_genoeg (p g e : Nat) (h : p ≤ g + e) : legitiemeVordering p g e = 0 ∧ legitiemeVordering 60000 20000 10000 = 30000 := by
  refine ⟨?_, by decide⟩
  simp only [legitiemeVordering]; omega

/-! ## Stukken en inlichtingen (art. 4:78) -/

/-- Bij wie de legitimaris moet zijn (art. 4:78). -/
@[artikel "4:78" 1, artikel "4:78" 2]
inductive Boedelhouder where
  | erfgenaam
  | executeur (metBeheer : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:78 lid 1: moet deze persoon stukken en inlichtingen geven? Lid 2: dezelfden kan de kantonrechter oproepen om de boedelbeschrijving onder ede te bevestigen. -/
@[artikel "4:78" 1, artikel "4:78" 2]
def Boedelhouder.moetInlichten (legitimarisIsErfgenaam : Bool) : Boedelhouder → Bool
  | .erfgenaam => !legitimarisIsErfgenaam
  | .executeur beheer => !legitimarisIsErfgenaam && beheer
  | .ander => false

/-- **Een onterfde dochter mag de bankafschriften van haar vader bij haar broers opvragen, maar volgens dit artikel niet bij de bank.** -/
theorem art4_78_bank : Boedelhouder.erfgenaam.moetInlichten false = true ∧ (Boedelhouder.executeur false).moetInlichten false = false ∧ Boedelhouder.ander.moetInlichten false = false ∧
    WettelijkRecht.somIneens.inzageAlsLegitimaris false = true := by decide

/-- De drie maanden zijn hard: een dag te laat verworpen, en de waarde gaat van de legitieme af. -/
theorem art4_72_dagTeLaat : (Nagelaten.erfdeel true false).aftrek 80000 (Datum.nr ⟨2026, 1, 12⟩) (some (Datum.nr ⟨2026, 4, 14⟩)) = 80000 := by decide +kernel

/-- **Elk bezwaar van art. 4:73 is op zichzelf genoeg om een legaat vrij te verwerpen**, en zonder bezwaar kan het niet. -/
theorem art4_73_elkBezwaar (a b c d e : Bool) : (Nagelaten.legaat a b c d e).vrijTeVerwerpen = false ↔ a = false ∧ b = false ∧ c = false ∧ d = false ∧ e = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Wetgeving.BurgerlijkWetboek
