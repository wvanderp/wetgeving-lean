import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVermogen

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 1 en 4: de algemene vergadering van een bv (art. 2:187 en 2:217–2:238)

Bron: BWBR0003045, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie vergaderrecht heeft (art. 2:227 lid 1 en 2) -/

/-- Iemand die in de vergadering van een bv wil komen. -/
@[artikel "2:227" 1, artikel "2:227" 2]
inductive Vergaderpersoon where
  /-- `zonderStem`: door vruchtgebruik of pand, of omdat zijn aandelen stemrechtloos zijn. -/
  | aandeelhouder (zonderStem : Bool)
  /-- `inStatuten`: de statuten (of een orgaan dat zij aanwijzen) verbinden vergaderrecht aan zijn certificaat. -/
  | certificaathouder (inStatuten : Bool)
  /-- Vruchtgebruiker of pandhouder, met of zonder stem; `statutenGeven` en `andersBepaald` zoals in art. 2:197 lid 4 en 2:198 lid 4. `bekendBijBv`: de bv heeft zijn recht erkend of ingeschreven, het is aan haar betekend, of zij was zelf partij (art. 2:196a lid 1). -/
  | beperktGerechtigde (metStem statutenGeven andersBepaald : Bool) (bekendBijBv : Bool := true)
  | bestuurderOfCommissaris
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 2:227 lid 1 en 2: hij heeft vergaderrecht: komen en het woord voeren. -/
@[artikel "2:227" 1, artikel "2:227" 2]
def Vergaderpersoon.vergaderrecht : Vergaderpersoon → Bool
  | .aandeelhouder _ => true
  | .certificaathouder s => s
  | .beperktGerechtigde m s a bekend => vergaderrechtBijBeperktRecht true m s a bekend
  | .bestuurderOfCommissaris | .buitenstaander => false

/-! ## De beursgenoteerde bv (art. 2:187) -/

/-- Een regel over de vergadering van een bv die art. 2:187 voor een beursgenoteerde bv vervangt door die van de nv. -/
@[artikel "2:187"]
inductive VervangenBvRegel where
  /-- 2:223 lid 1, door 2:113 lid 5 -/ | wijzeVanOproepen
  /-- 2:224 lid 1 en 3, door 2:114 lid 1 en 3 -/ | inhoudOproeping
  /-- 2:224a lid 1, door 2:114a lid 1 -/ | agendaverzoek
  /-- 2:225, door 2:115 lid 2 -/ | oproeptermijn
  /-- 2:227 lid 5, eerste zin, door 2:117 lid 7 -/ | volmacht
  /-- 2:227b, door 2:117b -/ | stemVooraf
  /-- 2:220 lid 1 en 2:228 worden niet vervangen. -/ | nietVervangen
  deriving DecidableEq, Repr

/-- Art. 2:187: voor een bv waarvan aandelen of certificaten op een gereglementeerde markt staan, geldt hier de regel van de nv. -/
@[artikel "2:187"]
def VervangenBvRegel.nvRegelGeldt (r : VervangenBvRegel) (n : Notering) : Bool := n.beurs && r != .nietVervangen

vereist WetOpHetFinancieelToezicht art "1:1" voor VervangenBvRegel.nvRegelGeldt omdat "art. 2:187: een gereglementeerde markt"

/-- Artikelen van titel 4 die een beursgenoteerde bv naast haar eigen titel moet toepassen (art. 2:187), voor zover zij geen regel van titel 5 vervangen. -/
@[artikel "2:187"]
inductive AanvullendNvArtikel where
  /-- 2:114b -/ | bedenktijd
  /-- 2:117 lid 6, tweede volzin -/ | volmachtElektronischMelden
  /-- 2:117c -/ | ontvangstbevestiging
  /-- 2:119 en 2:120 lid 5 en 6 -/ | registratiedagEnStemuitslag
  /-- 2:129 lid 1, tweede zin -/ | strategieBijBestuur
  /-- 2:135 lid 1, 4 en 9, 2:135a, 2:135b en 2:145 lid 2 -/ | bezoldigingsbeleid
  /-- 2:142b -/ | zetelverdeling
  /-- 2:167–2:170 -/ | verbondenPartijen
  /-- 2:86c, 2:98 lid 2 en 2:107a: niet genoemd. -/ | nietGenoemd
  deriving DecidableEq, Repr

/-- Art. 2:187: het artikel geldt voor deze bv. -/
@[artikel "2:187"]
def AanvullendNvArtikel.geldtVoorBv (a : AanvullendNvArtikel) (n : Notering) : Bool := n.beurs && a != .nietGenoemd

/-- **Een bv op de beurs volgt voor haar vergadering en beloningen de regels van de nv, maar niet voor alles.** Grote overnames hoeven niet langs de aandeelhouders (art. 2:107a is niet genoemd), en een notering in New York verandert niets. -/
theorem art2_187_beurs (r : VervangenBvRegel) (a : AanvullendNvArtikel) : r.nvRegelGeldt .gereglementeerdeMarkt = decide (r ≠ .nietVervangen) ∧ r.nvRegelGeldt .vergelijkbaarBuitenEU = false ∧ r.nvRegelGeldt .geen = false ∧
    a.geldtVoorBv .gereglementeerdeMarkt = decide (a ≠ .nietGenoemd) ∧ a.geldtVoorBv .multilateraleHandelsfaciliteit = false := by cases r <;> cases a <;> decide

-- Art. 2:187 noemt ook art. 2:117 lid 6, tweede volzin, 2:117c en 2:120 lid 6.
attribute [artikel "2:187"] volmachtElektronischTeMelden stembevestiging

/-- Art. 2:187, tweede tot en met vierde zin: welke bepaling van titel 5 bij een beursgenoteerde bv wordt gelezen voor de bepaling van titel 4 die in het toegepaste artikel staat. Wat het artikel niet noemt, blijft staan. -/
@[artikel "2:187"]
def art2_187_leesAls (toegepast staat : String) : String :=
  let paren : List (String × String) := match toegepast with
    | "2:114b" => [("2:132 lid 1", "2:242 lid 1"), ("2:134 lid 1", "2:244 lid 1"), ("2:142 lid 1", "2:252 lid 1"), ("2:144 lid 1", "2:254 lid 1"), ("2:161a lid 1", "2:271a lid 1")]
    | "2:142b" | "2:168" | "2:169 lid 3" => [("2:129a", "2:239a")]
    | "2:169 lid 4" => [("2:129 lid 6", "2:239 lid 6"), ("2:140 lid 5", "2:250 lid 5")]
    | _ => []
  (paren.lookup staat).getD staat

/-- **Waar de regel over de bedenktijd de ontslagregel van de nv noemt, geldt voor een beurs-bv die van de bv.** In artikelen die 2:187 hier niet noemt, blijft staan wat er staat. -/
theorem art2_187_gelezen : art2_187_leesAls "2:114b" "2:134 lid 1" = "2:244 lid 1" ∧ art2_187_leesAls "2:114b" "2:161a lid 1" = "2:271a lid 1" ∧ art2_187_leesAls "2:114b" "2:132 lid 1" = "2:242 lid 1" ∧ art2_187_leesAls "2:114b" "2:142 lid 1" = "2:252 lid 1" ∧
    art2_187_leesAls "2:114b" "2:144 lid 1" = "2:254 lid 1" ∧ art2_187_leesAls "2:142b" "2:129a" = "2:239a" ∧ art2_187_leesAls "2:168" "2:129a" = "2:239a" ∧ art2_187_leesAls "2:169 lid 3" "2:129a" = "2:239a" ∧
    art2_187_leesAls "2:169 lid 4" "2:129 lid 6" = "2:239 lid 6" ∧ art2_187_leesAls "2:169 lid 4" "2:140 lid 5" = "2:250 lid 5" ∧ art2_187_leesAls "2:120" "2:134 lid 1" = "2:134 lid 1" := by decide

/-- Art. 2:187, tweede zin, slot, met 2:114b lid 10: deze persoon telt bij de bedenktijd van een beurs-bv als aandeelhouder: ook een certificaathouder, als hij "het vergaderrecht bedoeld in artikel 220 lid 2" heeft. Of de bv aan de uitgifte meewerkte,
zoals bij de nv, maakt niet uit. -/
@[artikel "2:187"]
def Vergaderpersoon.teltBijBedenktijd : Vergaderpersoon → Bool
  | .aandeelhouder _ => true
  | .certificaathouder inStatuten => (Vergaderpersoon.certificaathouder inStatuten).vergaderrecht
  | _ => false

/-- **Een certificaathouder zonder vergaderrecht telt bij de bedenktijd van een beurs-bv niet mee**, ook niet als de bv aan zijn certificaat meewerkte. Bij een nv beslist juist die medewerking. -/
theorem art2_187_certificaathouder : (Vergaderpersoon.certificaathouder false).teltBijBedenktijd = false ∧ (Vergaderpersoon.certificaathouder true).teltBijBedenktijd = true ∧ (Vergaderpersoon.aandeelhouder true).teltBijBedenktijd = true ∧ Vergaderpersoon.bestuurderOfCommissaris.teltBijBedenktijd = false ∧
    Notering.gereglementeerdeMarkt.metMedewerking false true = .gereglementeerdeMarkt ∧ Notering.gereglementeerdeMarkt.metMedewerking false false = .geen := by decide

/-- **Wie bij een beurs-bv elektronisch stemt, krijgt daar bericht van, en zijn volmacht kan hij per e-mail melden.** Buiten de beurs is dat laatste niet verplicht. -/
theorem art2_187_melden : AanvullendNvArtikel.ontvangstbevestiging.geldtVoorBv .gereglementeerdeMarkt = true ∧ AanvullendNvArtikel.volmachtElektronischMelden.geldtVoorBv .gereglementeerdeMarkt = true ∧ AanvullendNvArtikel.ontvangstbevestiging.geldtVoorBv .geen = false ∧
    volmachtElektronischTeMelden .gereglementeerdeMarkt = true ∧ volmachtElektronischTeMelden .geen = false ∧ (stembevestiging true .gereglementeerdeMarkt 0 none true false).1 = true := by decide

/-! ## Bevoegdheid en bijeenroepen (art. 2:217–2:222) -/

-- Art. 2:217 en 2:219 luiden als art. 2:107 en 2:109; art. 2:221 lid 2 en 3 als art. 2:111 lid 2 en 3.
attribute [artikel "2:217" 1] art2_107_bevoegd
attribute [artikel "2:217" 2] art2_107_lid2_antwoorden
attribute [artikel "2:219"] art2_109_magBijeenroepen
attribute [artikel "2:221" 2] art2_111_lid2_geldig
attribute [artikel "2:221" 3] art2_111_lid3_open

/-- Art. 2:218: in het boekjaar is er ten minste één vergadering geweest, of één keer besloten door de jaarrekening te tekenen (art. 2:210 lid 5) of buiten vergadering (art. 2:238 lid 1). -/
@[artikel "2:218"]
def art2_218_voldaan (vergaderingen : Nat) (jaarrekening : Option Directievaststelling) (besluitenBuitenVergadering : Nat) : Bool := decide (0 < vergaderingen + besluitenBuitenVergadering) || jaarrekening.any (·.gevolg.1)

/-- Een algemene vergadering die er moest zijn (art. 2:222): "een bij artikel 218 of de statuten voorgeschreven algemene vergadering". -/
@[artikel "2:222"]
inductive Vergaderplicht where
  /-- Art. 2:218: in het boekjaar dat op deze dag eindigt, met wat er dat jaar is gebeurd. -/
  | boekjaar (einde : Dag) (vergaderingen : Nat) (jaarrekening : Option Directievaststelling) (besluitenBuitenVergadering : Nat)
  /-- De statuten schrijven een vergadering uiterlijk op deze dag voor. -/
  | statuten (uiterlijk : Dag) (gehouden : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:222: (de laatste dag voor deze vergadering, aan de plicht is voldaan). Een besluit zonder vergadering telt voor art. 2:218 ook. -/
@[artikel "2:222", artikel "2:218"]
def Vergaderplicht.stand : Vergaderplicht → Dag × Bool
  | .boekjaar einde n j b => (einde, art2_218_voldaan n j b)
  | .statuten uiterlijk gehouden => (uiterlijk, gehouden)

/-- Art. 2:222 en 2:221 lid 1: iedere aandeelhouder of andere vergadergerechtigde wordt gemachtigd als een verplichte vergadering uitblijft, zoals bij de nv (art. 2:112), maar de
rechter "wijst het verzoek af, indien een zwaarwichtig belang van de vennootschap zich tegen het houden van een algemene vergadering verzet". -/
@[artikel "2:222", artikel "2:221" 1]
def art2_222_machtiging (plicht : Vergaderplicht) (vandaag : Dag) (vergadergerechtigd redelijkBelang gehoord zwaarwichtigBelangVerzet : Bool) : Bool :=
  art2_112_machtiging plicht.stand.1 vandaag plicht.stand.2 vergadergerechtigd redelijkBelang gehoord && !zwaarwichtigBelangVerzet

/-- Art. 2:111 lid 1 en 2:221 lid 1, laatste zin: wie de vergadering leidt, als nummer: "Hij kan tevens iemand aanwijzen, die met de leiding van de algemene vergadering zal zijn belast". `gewoon`: wie haar anders leidt. -/
@[artikel "2:111" 1, artikel "2:221" 1]
def vergaderingLeider (aangewezenDoorRechter : Option Nat) (gewoon : Nat) : Nat := aangewezenDoorRechter.getD gewoon

/-- **Vertrouwt de rechter de eigen voorzitter niet, dan zet hij er een ander neer.** Heeft een bv het hele jaar alleen per mail besloten, dan hoeft er geen vergadering te komen. -/
theorem art2_222_perMail : vergaderingLeider (some 9) 1 = 9 ∧ vergaderingLeider none 1 = 1 ∧ art2_222_machtiging (.boekjaar 10 0 none 5) 11 true true true false = false ∧ art2_222_machtiging (.boekjaar 10 0 none 0) 11 true true true false = true ∧
    art2_222_machtiging (.boekjaar 10 0 none 0) 10 true true true false = false ∧ art2_222_machtiging (.statuten 10 false) 11 true true true false = true ∧ art2_222_machtiging (.statuten 10 true) 11 true true true false = false := by decide

/-- Art. 2:220 lid 1 en 2: de houders vertegenwoordigen genoeg: een honderdste van het geplaatste kapitaal, of de lagere drempel uit de statuten. Certificaathouders tellen mee als zij vergaderrecht hebben. -/
@[artikel "2:220" 1, artikel "2:220" 2]
def Vergaderverzoek.genoegBv (v : Vergaderverzoek) : Bool := decide (v.geplaatst ≤ 100 * v.kapitaal) || v.statutenDrempel.any fun d => decide (d ≤ v.kapitaal)

/-- Art. 2:220 en 2:221 lid 1: de voorzieningenrechter verleent op deze dag de machtiging: het verzoek was in orde, de vergadering komt er niet binnen vier weken (of een kortere termijn uit de statuten, in dagen; de Algemene termijnenwet verlengt alleen de vier weken uit de wet), en er is geen zwaarwichtig belang van de bv tegen.
Het bestuur kan nog acht dagen vooraf oproepen (art. 2:225). Voor een beursgenoteerde bv past de oproeping van 42 dagen (art. 2:187) nooit binnen de vier weken; ook daar is met acht dagen gerekend. -/
@[artikel "2:220" 1, artikel "2:220" 3, artikel "2:221" 1]
def Vergaderverzoek.machtigingBv (v : Vergaderverzoek) (statutenDagen : Option Nat) (zwaarwichtigBelangVerzet : Bool) (op : Dag) : Bool :=
  v.genoegBv && v.goedGedaan && art2_111_lid1_kanVerlenen v.gehoord v.redelijkBelang && !zwaarwichtigBelangVerzet &&
    (v.blijftUit 4 8 op || statutenDagen.any fun n => decide (n < 28) && v.verzochtOp.any fun d => decide (d ≤ op ∧ d + n < v.vergaderingOp.getD (op + 8)))

/-- **Met één procent kun je bij een bv een vergadering afdwingen, bij een nv met tien.** Het moet ook sneller: vier weken in plaats van zes. Daar staat tegenover dat de bv zich op een zwaarwichtig belang kan beroepen. -/
theorem art2_220_eenProcent : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Vergaderverzoek := { kapitaal := 1, geplaatst := 100, verzochtOp := some d }
    v.machtigingBv none false (d + 28) = true ∧ v.machtiging (d + 42) = false ∧ ({ v with geplaatst := 101 } : Vergaderverzoek).machtigingBv none false (d + 28) = false ∧ ({ v with geplaatst := 1000, statutenDrempel := some 1 } : Vergaderverzoek).machtigingBv none false (d + 28) = true ∧ ({ v with geplaatst := 1000, statutenDrempel := some 2 } : Vergaderverzoek).machtigingBv none false (d + 28) = false ∧
    v.machtigingBv none true (d + 28) = false ∧ ({ v with vergaderingOp := some (d + 28) } : Vergaderverzoek).machtigingBv (some 63) false (d + 28) = false ∧ ({ v with vergaderingOp := some (d + 29) } : Vergaderverzoek).machtigingBv (some 63) false (d + 28) = true ∧ ({ v with vergaderingOp := some (d + 28) } : Vergaderverzoek).machtigingBv (some 14) false (d + 28) = true ∧
    ({ v with redelijkBelang := false } : Vergaderverzoek).machtigingBv none false (d + 28) = false ∧ ({ v with vorm := .elektronisch } : Vergaderverzoek).machtigingBv none false (d + 28) = true ∧ ({ v with vorm := .elektronisch, statutenWeigerenElektronisch := true } : Vergaderverzoek).machtigingBv none false (d + 28) = false ∧
    ({ v with statutenWeigerenElektronisch := true } : Vergaderverzoek).machtigingBv none false (d + 28) = true ∧ ({ v with verzochtOp := none } : Vergaderverzoek).machtigingBv none false (d + 28) = false  ∧
    v.machtigingBv none false (d + 20) = false ∧ v.machtigingBv none false (d + 21) = true ∧ ({ v with vorm := .mondeling } : Vergaderverzoek).machtigingBv none false (d + 28) = false ∧
    ({ v with gehoord := false } : Vergaderverzoek).machtigingBv none false (d + 28) = false := by decide +kernel

/-- **Zeggen de statuten twee weken, dan is maandag te laat als die op zaterdag aflopen.** De vier weken uit de wet lopen dan wel door tot maandag. -/
theorem art2_220_statutair : let d := Datum.nr ⟨2026, 9, 5⟩; let v : Vergaderverzoek := { kapitaal := 1, geplaatst := 100, verzochtOp := some d }
    ({ v with vergaderingOp := some (d + 16) } : Vergaderverzoek).machtigingBv (some 14) false d = true ∧ ({ v with vergaderingOp := some (d + 14) } : Vergaderverzoek).machtigingBv (some 14) false d = false ∧
    ({ v with vergaderingOp := some (d + 30) } : Vergaderverzoek).machtigingBv none false d = false ∧ ({ v with vergaderingOp := some (d + 31) } : Vergaderverzoek).machtigingBv none false d = true ∧ ({ v with vergaderingOp := some (d + 16) } : Vergaderverzoek).machtigingBv (some 14) false (d - 1) = false ∧
    v.machtigingBv (some 14) false (d + 6) = false ∧ v.machtigingBv (some 14) false (d + 7) = true ∧ ({ v with verzochtOp := none } : Vergaderverzoek).machtigingBv (some 14) false (d + 90) = false ∧
    ({ v with vergaderingOp := some (d + 30) } : Vergaderverzoek).machtigingBv (some 28) false d = false ∧ ({ v with vergaderingOp := some (d + 30) } : Vergaderverzoek).machtigingBv (some 27) false d = true := by decide +kernel

/-- **Een eenmans-bv hoeft nooit te vergaderen**: de jaarrekening tekenen is genoeg. Blijft alles uit, dan kan zelfs de kleinste aandeelhouder naar de rechter. -/
theorem art2_218_eenmans (g : Bool) : art2_218_voldaan 0 (some { aandeelhouders := [1], bestuurders := [1], getekend := [1] }) 0 = true ∧ art2_218_voldaan 0 none 0 = false ∧ art2_218_voldaan 1 none 0 = true ∧ art2_218_voldaan 0 none 1 = true ∧
    art2_218_voldaan 0 (some { aandeelhouders := [1, 2], bestuurders := [1], getekend := [1] }) 0 = false ∧ art2_222_machtiging (.boekjaar 10 0 none 0) 11 true true true false = true ∧ art2_222_machtiging (.boekjaar 10 0 none 0) 11 true false true false = false ∧
    art2_222_machtiging (.boekjaar 10 0 none 0) 11 true true true true = false ∧ art2_112_machtiging 10 11 false true true true = true ∧ art2_107_bevoegd none true = true ∧ art2_107_bevoegd (some .bestuur) true = false ∧ art2_107_lid2_antwoorden true true = false ∧
    art2_109_magBijeenroepen .raadVanCommissarissen g = true ∧ art2_111_lid2_geldig true g = true ∧ art2_111_lid3_open .cassatie = false := by cases g <;> decide

/-! ## De oproeping (art. 2:223–2:226) -/

/-- Art. 2:223: zo kan een aandeelhouder of andere vergadergerechtigde van een bv worden opgeroepen: per brief aan het adres in het register, of per e-mail aan zijn adres als de statuten dat niet uitsluiten. Of hij met e-mail
instemt, maakt sinds 2027 niet meer uit. Bij een beursgenoteerde bv komt de website in de
plaats van de brief (art. 2:187 en 2:113 lid 5). -/
@[artikel "2:223" 1, artikel "2:223" 2, artikel "2:187"]
def art2_223_kan (notering : Notering) (statutenGeenEmail : Bool) : Oproepmiddel → Bool
  | .landelijkDagblad => false
  | .brief => !VervangenBvRegel.wijzeVanOproepen.nvRegelGeldt notering
  | .email _ leesbaar _ zijnAdres => leesbaar && zijnAdres && !statutenGeenEmail
  | .website => VervangenBvRegel.wijzeVanOproepen.nvRegelGeldt notering

/-- Art. 2:223, 2:187 en 2:221 lid 1: met deze middelen samen is hij goed opgeroepen. Stelde de voorzieningenrechter "de vorm" vast, dan geldt die. Bij een beursgenoteerde bv is de
aankondiging op internet er altijd bij, zoals bij de nv (`Opgeroepene.goedOpgeroepen`). -/
@[artikel "2:223" 1, artikel "2:223" 2, artikel "2:187", artikel "2:221" 1]
def art2_223_goedOpgeroepen (notering : Notering) (statutenGeenEmail : Bool) (vormRechter : Option Oproepmiddel) (middelen : List Oproepmiddel) : Bool :=
  match vormRechter with
  | some v => middelen.contains v
  | none => middelen.any (art2_223_kan notering statutenGeenEmail) && (!VervangenBvRegel.wijzeVanOproepen.nvRegelGeldt notering || middelen.contains .website)

/-- **Zegt de rechter dat het in de krant moet, dan is dat ook bij een bv de goede vorm**, en een brief dan niet meer. Een bv op de beurs kan niet met alleen een e-mail volstaan. -/
theorem art2_223_rechter : let f := art2_223_goedOpgeroepen; let b := Notering.gereglementeerdeMarkt; let mail := Oproepmiddel.email true true true
    f .geen false (some .landelijkDagblad) [.landelijkDagblad] = true ∧ f .geen false (some .landelijkDagblad) [.brief] = false ∧ f .geen false none [.landelijkDagblad] = false ∧
    f .geen false none [.brief] = true ∧ f .geen false none [mail] = true ∧ f .geen false none [] = false ∧ f b false none [mail] = false ∧ f b false none [mail, .website] = true ∧
    f b false none [.website] = true ∧ f b false (some .brief) [.brief] = true := by decide

/-- Art. 2:223 lid 1: opgeroepen zijn "de aandeelhouders en overige vergadergerechtigden", ieder op een goede manier. Per persoon met welke middelen. -/
@[artikel "2:223" 1]
def art2_223_allenOpgeroepen (notering : Notering) (statutenGeenEmail : Bool) (vormRechter : Option Oproepmiddel) (l : List (Vergaderpersoon × List Oproepmiddel)) : Bool :=
  l.all fun (p, m) => !p.vergaderrecht || art2_223_goedOpgeroepen notering statutenGeenEmail vormRechter m

/-- **Vergeet een bv één certificaathouder met vergaderrecht, dan is niet iedereen opgeroepen.** Een certificaathouder zonder vergaderrecht hoeft geen brief. -/
theorem art2_223_vergeten : let f := art2_223_allenOpgeroepen .geen false none
    f [(.aandeelhouder false, [.brief]), (.certificaathouder true, [])] = false ∧ f [(.aandeelhouder true, [.brief]), (.certificaathouder true, [.brief])] = true ∧ f [(.aandeelhouder false, [.brief]), (.certificaathouder false, [])] = true ∧ f [(.aandeelhouder true, [])] = false := by decide

/-- Hoeveel dagen voor de vergadering de oproeping er ten minste is (art. 2:225): acht, en bij een beursgenoteerde bv 42 (art. 2:187 en 2:115 lid 2). -/
@[artikel "2:225", artikel "2:187"]
def art2_225_oproepdagen (n : Notering) : Nat := if VervangenBvRegel.oproeptermijn.nvRegelGeldt n then gewoneOproepdagen n else 8

/-- Art. 2:224a lid 1 en 2: hun deel van het kapitaal is genoeg: een honderdste, of minder volgens de statuten. -/
@[artikel "2:224a" 1, artikel "2:224a" 2]
def Agendaverzoek.genoegBv (a : Agendaverzoek) : Bool :=
  let k := a.kapitaal + a.viaCertificaten
  decide (a.geplaatst ≤ 100 * k) || a.statutenNoemer.any fun n => decide (a.geplaatst ≤ n * k)

/-- Art. 2:224a: een onderwerp moet op de agenda: een honderdste van het kapitaal (of minder volgens de statuten), schriftelijk verzocht, uiterlijk op de dertigste dag voor de vergadering ontvangen, en geen zwaarwichtig belang van de bv ertegen. Redenen hoeven er niet bij.
Bij een beursgenoteerde bv geldt art. 2:114a lid 1. -/
@[artikel "2:224a" 1, artikel "2:224a" 2, artikel "2:224a" 3, artikel "2:187"]
def Agendaverzoek.moetOpAgendaBv (a : Agendaverzoek) (n : Notering) (vergadering : Dag) (zwaarwichtigBelangVerzet : Bool) : Bool :=
  if VervangenBvRegel.agendaverzoek.nvRegelGeldt n then a.moetOpAgenda vergadering
  else a.genoegBv && a.vorm.voldoet a.statutenWeigerenElektronisch && decide (a.ontvangen + min 30 (a.statutenDagen.getD 30) ≤ vergadering) && !zwaarwichtigBelangVerzet

/-- Een besluit in een vergadering van een bv. -/
@[artikel "2:224" 1, artikel "2:224" 2, artikel "2:225", artikel "2:226" 1, artikel "2:226" 3]
structure VergaderbesluitBv where
  opgeroepen : Option Dag
  vergadering : Dag
  /-- Opgeroepen krachtens een machtiging van de voorzieningenrechter (art. 2:221). -/
  machtiging : Option Oproepmachtiging := none
  notering : Notering := .geen
  onderwerp : Agendering := .inOproeping
  /-- Het verzoek van art. 2:224a om dit onderwerp te behandelen, en of een zwaarwichtig belang van de bv zich daartegen verzet. -/
  agendaverzoek : Option (Agendaverzoek × Bool) := none
  /-- De plaats in de statuten kan ook buiten Nederland zijn (art. 2:226 lid 1). -/
  plaats : Vergaderplaats := { gemeente := 1, woonplaats := 1 }
  toegang : Toegangsvorm := .fysiek
  /-- Wat is geregeld over vergaderen op afstand (art. 2:227a). -/
  toegangsregeling : Toegangsregeling := {}
  /-- Op de vergadering wordt de jaarrekening vastgesteld (art. 2:117aa lid 2 onder a, via art. 2:227a lid 6). -/
  overJaarrekening : Bool := false
  /-- De vennootschap houdt deze vergadering volgens het recht van vóór 2027 (`toegangsversie`). -/
  kiestOudRecht : Bool := false
  /-- Alle vergadergerechtigden stemden ermee in dat toch, of over dit onderwerp, wordt besloten (art. 2:224 lid 2 en 2:225). -/
  allenStemmenIn : Bool := false
  /-- Alle vergadergerechtigden stemden in met de plaats (art. 2:226 lid 3). -/
  allenStemmenInMetPlaats : Bool := false
  /-- Bestuurders en commissarissen konden vooraf adviseren. -/
  adviesMogelijk : Bool := false
  stemming : Stemming
  deriving DecidableEq, Repr

/-- Art. 2:224 lid 2 en 2:224a lid 1: het onderwerp is goed aangekondigd. Art. 2:224 lid 2 kent alleen een aankondiging "bij de oproeping", anders dan art. 2:114 lid 2 bij de nv. Maar
een onderwerp waarom houders tijdig verzochten, "wordt opgenomen in de oproeping of op dezelfde wijze aangekondigd" (art. 2:224a lid 1). Lezing: zo'n latere aankondiging telt, mits
binnen de termijn van de oproeping. Andere lezing, naar de letter van art. 2:224 lid 2: ook dan is instemming van alle vergadergerechtigden nodig. -/
@[artikel "2:224" 2, artikel "2:224a" 1]
def VergaderbesluitBv.aangekondigd (b : VergaderbesluitBv) : Bool := match b.onderwerp with
  | .inOproeping => true
  | .later op wijze => wijze && oproepingOpTijd b.machtiging (art2_225_oproepdagen b.notering) op b.vergadering &&
      b.agendaverzoek.any fun (a, zwaarwichtig) => a.moetOpAgendaBv b.notering b.vergadering zwaarwichtig
  | .niet => false

/-- Art. 2:226 lid 1 en 2:227a: de vergadering wordt gehouden waar dat hoort: op de juiste plaats, of zonder plaats als zij alleen digitaal mag zijn. Lezing: een digitale vergadering die niet mag, is er een "elders dan
behoort" (lid 3). Onder het recht van vóór 2027 mag het nooit. Bij een hybride vergadering telt hier alleen de zaal. -/
@[artikel "2:226" 1, artikel "2:227a" 1]
def VergaderbesluitBv.waarHetHoort (b : VergaderbesluitBv) : Bool :=
  if b.toegang == .digitaal then toegangsversie b.vergadering b.kiestOudRecht == .vanaf2027 && b.toegangsregeling.toegestaan b.notering b.overJaarrekening .digitaal else b.plaats.volgensRegel

/-- Art. 2:224 lid 2, 2:225 en 2:226 lid 3: er kan een wettig besluit worden genomen. Een gebrek in de oproeping, het onderwerp of de plaats is te herstellen als alle vergadergerechtigden instemmen en bestuurders en commissarissen konden adviseren. Instemmen met de plaats is niet
instemmen met een te late oproeping, en omgekeerd. -/
@[artikel "2:224" 2, artikel "2:225", artikel "2:226" 1, artikel "2:226" 3]
def VergaderbesluitBv.wettig (b : VergaderbesluitBv) : Bool :=
  ((b.opgeroepen.any (oproepingOpTijd b.machtiging (art2_225_oproepdagen b.notering) · b.vergadering) && b.aangekondigd) || (b.allenStemmenIn && b.adviesMogelijk)) &&
    (b.waarHetHoort || (b.allenStemmenInMetPlaats && b.adviesMogelijk))

/-- **Een bv roept acht dagen van tevoren op, een nv vijftien.** Is het te laat, dan hoeft bij een bv niemand vóór het voorstel te zijn: het is genoeg dat iedereen goedvindt dat erover wordt gestemd. Bij een nv moeten dan alle stemmen voor zijn. -/
theorem art2_225_achtDagen : let v := Datum.nr ⟨2026, 9, 30⟩; let s : Stemming := { voor := 60, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }; let b : VergaderbesluitBv := { opgeroepen := some (v - 8), vergadering := v, stemming := s }
    b.wettig = true ∧ Vergaderbesluit.wettig { opgeroepen := some (v - 8), vergadering := v, stemming := s } = false ∧ ({ b with opgeroepen := some (v - 7) } : VergaderbesluitBv).wettig = false ∧ ({ b with opgeroepen := none, allenStemmenIn := true, adviesMogelijk := true } : VergaderbesluitBv).wettig = true ∧
    ({ b with opgeroepen := none, allenStemmenIn := true } : VergaderbesluitBv).wettig = false ∧ ({ b with opgeroepen := none, adviesMogelijk := true } : VergaderbesluitBv).wettig = false ∧ ({ b with onderwerp := .niet } : VergaderbesluitBv).wettig = false ∧ ({ b with plaats := { gemeente := 2, woonplaats := 1 } } : VergaderbesluitBv).wettig = false ∧
    ({ b with plaats := { gemeente := 9, inNederland := false, volgensStatuten := [9], woonplaats := 1 } } : VergaderbesluitBv).wettig = true ∧ ({ b with onderwerp := .later (v - 8) true } : VergaderbesluitBv).wettig = false ∧
    ({ b with plaats := { gemeente := 2, woonplaats := 1 }, allenStemmenInMetPlaats := true, adviesMogelijk := true } : VergaderbesluitBv).wettig = true ∧ ({ b with plaats := { gemeente := 2, woonplaats := 1 }, allenStemmenIn := true, adviesMogelijk := true } : VergaderbesluitBv).wettig = false ∧
    ({ b with opgeroepen := none, allenStemmenInMetPlaats := true, adviesMogelijk := true } : VergaderbesluitBv).wettig = false ∧ ({ b with plaats := { gemeente := 2, woonplaats := 1 }, allenStemmenInMetPlaats := true } : VergaderbesluitBv).wettig = false ∧ ({ b with notering := .gereglementeerdeMarkt } : VergaderbesluitBv).wettig = false ∧ ({ b with notering := .gereglementeerdeMarkt, opgeroepen := some (v - 42) } : VergaderbesluitBv).wettig = true ∧ ({ b with notering := .gereglementeerdeMarkt, opgeroepen := some (v - 41) } : VergaderbesluitBv).wettig = false ∧
    ({ b with notering := .multilateraleHandelsfaciliteit } : VergaderbesluitBv).wettig = true ∧ ({ b with machtiging := some { termijn := 3 }, opgeroepen := some (v - 3) } : VergaderbesluitBv).wettig = true ∧ ({ b with machtiging := some { termijn := 10 } } : VergaderbesluitBv).wettig = false ∧ ({ b with machtiging := some { termijn := 3, vermeld := false } } : VergaderbesluitBv).wettig = false := by decide +kernel

/-- **Een bv kan alleen online vergaderen als haar statuten dat toelaten, als er nood is of als iedereen het goedvindt.** Hybride vergadert zij in de zaal waar dat hoort. -/
theorem art2_226_digitaal : let v := Datum.nr ⟨2027, 5, 28⟩; let b : VergaderbesluitBv := { opgeroepen := some (v - 8), vergadering := v, toegang := .digitaal, stemming := { voor := 6, uitgebracht := 10 } }
    b.wettig = false ∧ ({ b with toegangsregeling := { statuten := [.digitaal] } } : VergaderbesluitBv).wettig = true ∧ ({ b with toegangsregeling := { statuten := [.digitaal] }, kiestOudRecht := true } : VergaderbesluitBv).wettig = false ∧
    ({ b with toegangsregeling := { statuten := [.digitaal] }, opgeroepen := some (Datum.nr ⟨2026, 12, 1⟩), vergadering := Datum.nr ⟨2026, 12, 31⟩ } : VergaderbesluitBv).wettig = false ∧ ({ b with allenStemmenInMetPlaats := true, adviesMogelijk := true } : VergaderbesluitBv).wettig = true ∧
    ({ b with toegangsregeling := { nood := some { uitzonderlijk := true, continuiteitInGevaar := true, inOproeping := true } } } : VergaderbesluitBv).wettig = true ∧
    ({ b with toegang := .hybride, toegangsregeling := { statuten := [.hybride] }, plaats := { gemeente := 2, woonplaats := 1 } } : VergaderbesluitBv).wettig = false ∧
    ({ b with toegangsregeling := { statuten := [.digitaal], omstandigheden := [{}] }, notering := .vergelijkbaarBuitenEU } : VergaderbesluitBv).wettig = true ∧
    ({ b with toegangsregeling := { statuten := [.digitaal], omstandigheden := [{}] }, notering := .vergelijkbaarBuitenEU, overJaarrekening := true } : VergaderbesluitBv).wettig = false := by decide +kernel

/-- **Wie tijdig om een onderwerp vraagt, krijgt het op de agenda, ook als de oproeping al weg is.** Zonder zo'n verzoek, te laat of op een andere wijze telt een latere aankondiging niet. -/
theorem art2_224a_naOproeping : let v := Datum.nr ⟨2026, 9, 30⟩; let a : Agendaverzoek := { kapitaal := 1, geplaatst := 100, ontvangen := v - 30 }
    let b : VergaderbesluitBv := { opgeroepen := some (v - 40), vergadering := v, onderwerp := .later (v - 8) true, agendaverzoek := some (a, false), stemming := { voor := 6, uitgebracht := 10 } }
    b.wettig = true ∧ ({ b with agendaverzoek := none } : VergaderbesluitBv).wettig = false ∧ ({ b with agendaverzoek := some (a, true) } : VergaderbesluitBv).wettig = false ∧
    ({ b with agendaverzoek := some ({ a with ontvangen := v - 29 }, false) } : VergaderbesluitBv).wettig = false ∧ ({ b with onderwerp := .later (v - 7) true } : VergaderbesluitBv).wettig = false ∧
    ({ b with onderwerp := .later (v - 8) false } : VergaderbesluitBv).wettig = false := by decide +kernel

/-- Art. 2:224 lid 1 en 3, 2:227a lid 1, tweede zin, en 2:187: de oproeping noemt de onderwerpen en, als je op afstand kunt meedoen, hoe dat gaat; bij een beursgenoteerde bv ook wat art. 2:114 lid 1 vraagt. Plaats en
tijd noemt lid 1 niet apart. Staat de bv op een beurs buiten de EU, dan geldt art. 2:227a lid 1 niet (lid 6) en art. 2:114 ook niet: dan hoeft de procedure er naar de letter niet in. Lezing: ook bij een noodvergadering (art. 2:227a lid 5) moet de procedure erin, al noemt dat lid alleen "de leden 2 en 3". -/
@[artikel "2:224" 1, artikel "2:227a" 1, artikel "2:227a" 6, artikel "2:187"]
def art2_224_volledig (n : Notering) (elektronischeDeelname : Bool) (vermeld : List Oproepgegeven) : Bool :=
  if VervangenBvRegel.inhoudOproeping.nvRegelGeldt n then art2_114_volledig n elektronischeDeelname false vermeld else
    vermeld.contains .onderwerpen && (!elektronischeDeelname || n.digitaleBeurskring || vermeld.contains .procedureElektronisch)

-- Art. 2:224 lid 3: een mededeling kan in de oproeping, of in een stuk op kantoor waarnaar zij verwijst, zoals art. 2:114 lid 3. Er staat "in de oproeping alsmede, in voorkomend geval, in het stuk", waar de nv "hetzij … hetzij" zegt; de README noemt de lezing.
attribute [artikel "2:224" 3] art2_114_lid3_meegedeeld

/-- **Een bv kan niet volstaan met een advertentie, en een nv niet zomaar met een brief.** Een bv kent al haar aandeelhouders uit het register. Alleen op de beurs komt de website in de plaats van de brief. -/
theorem art2_223_brief (s : Bool) : art2_223_kan .geen s .brief = true ∧ art2_223_kan .geen s .landelijkDagblad = false ∧ Opgeroepene.kan { opNaam := true } .brief = false ∧ Opgeroepene.kan { opNaam := true } .landelijkDagblad = true ∧ art2_223_kan .geen false (.email true true true) = true ∧
    art2_223_kan .geen false (.email false true false) = true ∧ art2_223_kan .geen true (.email true true true) = false ∧ art2_223_kan .geen false (.email true true false false) = false ∧ art2_223_kan .geen false (.email true false true) = false ∧ art2_223_kan .gereglementeerdeMarkt s .brief = false ∧ art2_223_kan .gereglementeerdeMarkt s .website = true ∧ art2_223_kan .geen s .website = false ∧
    art2_224_volledig .geen false [.onderwerpen] = true ∧ art2_224_volledig .geen false [.plaatsEnTijd] = false ∧ art2_224_volledig .gereglementeerdeMarkt false [.onderwerpen] = false ∧ art2_224_volledig .gereglementeerdeMarkt false [.onderwerpen, .plaatsEnTijd, .procedureVolmacht, .procedureDeelname, .websiteadres] = true ∧
    art2_224_volledig .geen true [.onderwerpen] = false ∧ art2_224_volledig .geen true [.onderwerpen, .procedureElektronisch] = true ∧ art2_224_volledig .vergelijkbaarBuitenEU true [.onderwerpen] = true ∧
    art2_114_lid3_meegedeeld false true false = false := by cases s <;> decide

/-- **Eén procent van de aandeelhouders van een bv zet iets op de agenda, tot een maand voor de vergadering.** Bij een nv is het drie procent en twee maanden, en moet er een reden bij. Gaat de bv naar de beurs, dan gaat zij mee met de nv. -/
theorem art2_224a_eenProcent : let v := Datum.nr ⟨2026, 9, 30⟩; let a : Agendaverzoek := { kapitaal := 1, geplaatst := 100, ontvangen := v - 30, metRedenenOfVoorstel := false }
    a.moetOpAgendaBv .geen v false = true ∧ a.moetOpAgenda v = false ∧ ({ a with ontvangen := v - 29 } : Agendaverzoek).moetOpAgendaBv .geen v false = false ∧ ({ a with geplaatst := 101 } : Agendaverzoek).moetOpAgendaBv .geen v false = false ∧ a.moetOpAgendaBv .geen v true = false ∧
    ({ a with geplaatst := 200, statutenNoemer := some 200 } : Agendaverzoek).moetOpAgendaBv .geen v false = true ∧ ({ a with geplaatst := 201, statutenNoemer := some 200 } : Agendaverzoek).moetOpAgendaBv .geen v false = false ∧ ({ a with ontvangen := v - 10, statutenDagen := some 10 } : Agendaverzoek).moetOpAgendaBv .geen v false = true ∧
    ({ a with statutenDagen := some 60 } : Agendaverzoek).moetOpAgendaBv .geen v false = true ∧ ({ a with vorm := .mondeling } : Agendaverzoek).moetOpAgendaBv .geen v false = false ∧ ({ a with vorm := .elektronisch } : Agendaverzoek).moetOpAgendaBv .geen v false = true ∧
    ({ a with kapitaal := 0 } : Agendaverzoek).moetOpAgendaBv .geen v false = false ∧ ({ a with kapitaal := 0, viaCertificaten := 1 } : Agendaverzoek).moetOpAgendaBv .geen v false = true ∧ a.moetOpAgendaBv .gereglementeerdeMarkt v false = false ∧
    ({ kapitaal := 3, geplaatst := 100, ontvangen := v - 60 } : Agendaverzoek).moetOpAgendaBv .gereglementeerdeMarkt v true = true := by decide +kernel

/-- Art. 2:226 lid 2: na de oprichting kan een vergaderplaats buiten Nederland in de statuten komen: met algemene stemmen van het hele kapitaal en instemming van alle vergadergerechtigden. -/
@[artikel "2:226" 2]
def art2_226_buitenland (s : Stemming) (allenStemmenIn : Bool) : Bool := s.eenstemmigVoltallig && allenStemmenIn

/-- **Een bv kan in haar statuten zetten dat zij in Antwerpen vergadert, een nv niet** (art. 2:116). Later toevoegen kan alleen als echt iedereen het wil, ook wie geen stem heeft. -/
theorem art2_226_antwerpen : let s : Stemming := { voor := 100, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }
    art2_226_buitenland s true = true ∧ art2_226_buitenland s false = false ∧ art2_226_buitenland { s with voor := 99 } true = false ∧ art2_226_buitenland { s with vertegenwoordigd := 99 } true = false := by decide

/-! ## Vergaderrecht en deelnemen (art. 2:227–2:227b) -/

/-- Art. 2:227 lid 1–3, 6 en 7: wat iemand in de vergadering mag. `opgeschort`: de statuten schorten het vergaderrecht op zolang hij een verplichting niet nakomt; `nietGemeld`: hij gaf niet op tijd aan dat hij komt, terwijl een geldig voorschrift (`art2_227_lid6_aanmelden`)
dat vraagt. Bij een beursgenoteerde bv beslist de registratiedag of hij als aandeelhouder telt (art. 2:187 en 2:119). -/
@[artikel "2:227" 2, artikel "2:227" 3, artikel "2:227" 6, artikel "2:227" 7]
def Vergaderpersoon.recht (p : Vergaderpersoon) (opgeschort nietGemeld : Bool) : Zaalrecht :=
  let mag := p.vergaderrecht && !opgeschort && !nietGemeld
  match p with
  | .aandeelhouder z => ⟨mag, mag, mag && !z, false⟩
  | .beperktGerechtigde m _ _ _ => ⟨mag, mag, mag && m, false⟩
  | .bestuurderOfCommissaris => ⟨true, true, false, true⟩
  | _ => ⟨mag, mag, false, false⟩

/-- **Wie stemloze aandelen heeft, mag wel komen en meepraten.** Een certificaathouder alleen als de statuten het zeggen; bij een nv telt of de vennootschap aan zijn certificaat meewerkte. Een bestuurder adviseert, en stemt niet als bestuurder. -/
theorem art2_227_zaal : (Vergaderpersoon.aandeelhouder true).recht false false = ⟨true, true, false, false⟩ ∧ (Vergaderpersoon.aandeelhouder false).recht false false = ⟨true, true, true, false⟩ ∧ (Vergaderpersoon.aandeelhouder false).recht true false = ⟨false, false, false, false⟩ ∧
    (Vergaderpersoon.aandeelhouder false).recht false true = ⟨false, false, false, false⟩ ∧ (Vergaderpersoon.certificaathouder true).recht false false = ⟨true, true, false, false⟩ ∧ (Vergaderpersoon.certificaathouder false).recht false false = ⟨false, false, false, false⟩ ∧ (Vergaderpersoon.beperktGerechtigde true false true).recht false false = ⟨true, true, true, false⟩ ∧
    (Vergaderpersoon.beperktGerechtigde false true false).recht false false = ⟨true, true, false, false⟩ ∧ (Vergaderpersoon.beperktGerechtigde false false false).recht false false = ⟨false, false, false, false⟩ ∧ Vergaderpersoon.bestuurderOfCommissaris.recht true true = ⟨true, true, false, true⟩ ∧ Vergaderpersoon.buitenstaander.recht false false = ⟨false, false, false, false⟩ ∧
    Vergaderpersoon.bestuurderOfCommissaris.vergaderrecht = false ∧ (Vergaderpersoon.beperktGerechtigde true true false false).recht false false = ⟨false, false, false, false⟩ := by decide

/-- Art. 2:227 lid 4: het vergaderrecht van een certificaathouder, vruchtgebruiker of pandhouder kan door een statutenwijziging worden afgenomen: met zijn instemming, of als dat bij de toekenning uitdrukkelijk was voorbehouden. -/
@[artikel "2:227" 4]
def art2_227_lid4_afnemen (stemtIn voorbehouden : Bool) : Bool := stemtIn || voorbehouden

-- Art. 2:227 lid 5 en 8: dezelfde vertegenwoordigers en dezelfde elektronische volmacht als art. 2:117 lid 1, 2 en 6; bij een beursgenoteerde bv kan niemand worden geweerd (art. 2:187).
attribute [artikel "2:227" 5, artikel "2:227" 8] Gemachtigde.toegelaten

/-- Art. 2:227 lid 6: de uiterste dag om je aan te melden mag zo worden gesteld: volgens de statuten, vermeld in de oproeping, en niet vroeger dan de derde dag voor de vergadering. Een dag na de vergadering is geen aanmelddag meer. -/
@[artikel "2:227" 6]
def art2_227_lid6_aanmelden (inStatuten inOproeping : Bool) (uiterlijk vergadering : Dag) : Bool := inStatuten && inOproeping && decide (vergadering ≤ uiterlijk + 3 ∧ uiterlijk ≤ vergadering)

/-- **Je advocaat mag altijd mee, en aanmelden kan tot drie dagen van tevoren.** Een nv mag zeven dagen vooraf papieren vragen. -/
theorem art2_227_advocaat (v : Bool) : Gemachtigde.beroepsbeoefenaar.toegelaten true true .geen = true ∧ Gemachtigde.ander.toegelaten true true .geen = false ∧ Gemachtigde.ander.toegelaten true true .gereglementeerdeMarkt = true ∧ art2_227_lid6_aanmelden true true 97 100 = true ∧ art2_227_lid6_aanmelden true true 96 100 = false ∧ art2_227_lid6_aanmelden true true 100 100 = true ∧ art2_227_lid6_aanmelden true true 101 100 = false ∧
    art2_117_lid3_inbewaring true true 96 100 .geen = true ∧ art2_227_lid6_aanmelden false true 97 100 = false ∧ art2_227_lid6_aanmelden true false 97 100 = false ∧ art2_227_lid4_afnemen false v = v ∧ art2_227_lid4_afnemen true v = true := by cases v <;> decide

/-- Art. 2:227a lid 3, 5 en 6: een voorwaarde aan het elektronische middel geldt. Anders dan bij de nv hoeft zij niet noodzakelijk te zijn; staat zij niet in de statuten zelf, dan moet de oproeping haar noemen. Ook
voor een bv op de beurs: lid 6 verklaart van art. 2:117aa alleen lid 2 tot en met 4 van toepassing. Alleen bij een noodvergadering van zo'n bv (`nood`) geldt art. 2:117aa lid 5, via lid 7 daarvan. -/
@[artikel "2:227a" 3, artikel "2:227a" 5, artikel "2:227a" 6, artikel "2:117aa" 7]
def Toegangsvoorwaarde.geldtBv (t : Toegangsvoorwaarde) (n : Notering) (nood : Bool := false) : Bool := if n.digitaleBeurskring && nood then t.geldt n else t.inStatutenZelf || t.inOproeping

/-- Art. 2:227a lid 1–3, 5 en 6: iemand kan op afstand meedoen aan een vergadering van een bv: de toegang is in orde, en hij voldoet aan elke voorwaarde die geldt. Het is een noodvergadering als de statuten deze vorm niet toelaten. -/
@[artikel "2:227a" 1, artikel "2:227a" 2, artikel "2:227a" 3, artikel "2:227a" 5, artikel "2:227a" 6]
def art2_227a_kanMeedoen (t : Toegangsregeling) (n : Notering) (overJaarrekening : Bool) (v : Toegangsvorm) (m : Vergadermiddel) (metStemrecht : Bool) (voorwaarden : List (Toegangsvoorwaarde × Bool)) : Bool :=
  t.opAfstand n overJaarrekening v m metStemrecht && voorwaarden.all fun (w, voldaan) => voldaan || !w.geldtBv n (!t.volgensStatuten n overJaarrekening v)

/-- **Een onnodige eis uit de statuten houdt bij een beurs-bv iemand buiten, behalve bij een noodvergadering.** -/
theorem art2_227a_onnodigeEis : let eis : Toegangsvoorwaarde := ⟨false, true, true⟩; let s : Toegangsregeling := { statuten := [.digitaal], omstandigheden := [{}] }; let nood : Toegangsregeling := { nood := some { uitzonderlijk := true, continuiteitInGevaar := true, inOproeping := true } }
    let b := Notering.gereglementeerdeMarkt
    art2_227a_kanMeedoen s b false .digitaal {} true [(eis, false)] = false ∧ art2_227a_kanMeedoen s b false .digitaal {} true [(eis, true)] = true ∧ art2_227a_kanMeedoen nood b false .digitaal {} true [(eis, false)] = true ∧
    art2_227a_kanMeedoen nood .geen false .digitaal {} true [(eis, false)] = false ∧ art2_227a_kanMeedoen {} b false .digitaal {} true [] = false := by decide

/-- **Een bv op de beurs mag een eis stellen die een nv op de beurs niet mag**: sinds 2027 vraagt de wet bij de bv niet meer dat zij redelijk en noodzakelijk is, behalve bij een noodvergadering. -/
theorem art2_227a_beurseisRuimer (inStatuten : Bool) : let t : Toegangsvoorwaarde := ⟨false, inStatuten, true⟩; let b := Notering.gereglementeerdeMarkt
    t.geldt b = false ∧ t.geldtBv b = true ∧ t.geldtBv b true = false ∧ t.geldtBv .geen true = true := by cases inStatuten <;> decide

/-- Art. 2:227b: een elektronische stem vooraf telt: de statuten staan het toe en zij is niet eerder dan op de dertigste dag voor de vergadering uitgebracht. Een brief noemt het artikel niet. Bij een beursgenoteerde bv geldt art. 2:117b,
dus moet `houder` ook op de registratiedag de aandelen hebben gehad en zijn ingeschreven; art. 2:227b zelf kent geen registratiedag.
Buiten de beurs staat de stem gelijk met een stem "ten tijde van de vergadering", en die komt toe aan wie dan aandeelhouder is (art. 2:227 lid 3): verkoopt hij eerder, dan telt zij niet.
`registratiedagStatuten`: noemen de statuten een registratiedag, dan gaat die voor (lezing; titel 5 zegt daar niets over). -/
@[artikel "2:227b", artikel "2:187"]
def art2_227b_telt (n : Notering) (houder : Aandelenperiode) (registratiedagStatuten : Option Dag) (inStatuten elektronisch : Bool) (uitgebracht vergadering : Dag) : Bool :=
  if VervangenBvRegel.stemVooraf.nvRegelGeldt n then houder.stemVoorafTelt inStatuten uitgebracht vergadering none
  else inStatuten && elektronisch && decide (vergadering ≤ uitgebracht + 30 ∧ uitgebracht ≤ vergadering) &&
    registratiedagStatuten.elim (houder.hadOp vergadering) houder.geregistreerdOp

/-- **Bij een bv kun je dertig dagen van tevoren elektronisch stemmen, maar niet per brief**; bij een nv 28 dagen, en per brief wel. Wie na zijn stem verkoopt, heeft bij een bv buiten de beurs
niet gestemd, tenzij de statuten een registratiedag kennen; op de beurs telt zijn stem wel. -/
theorem art2_227b_vooraf (e : Bool) : let h : Aandelenperiode := { gekregen := 0 }
    art2_227b_telt .geen h none true true 70 100 = true ∧ art2_227b_telt .geen h none true true 69 100 = false ∧ art2_227b_telt .geen h none true false 90 100 = false ∧ art2_227b_telt .geen h none false true 90 100 = false ∧ art2_227b_telt .geen h none true true 101 100 = false ∧ art2_227b_telt .geen h none true true 100 100 = true ∧
    art2_227b_telt .gereglementeerdeMarkt h none true false 72 100 = true ∧ art2_227b_telt .gereglementeerdeMarkt h none true e 71 100 = false ∧ Toegangsvoorwaarde.geldtBv ⟨false, true, false⟩ .geen = true ∧ Toegangsvoorwaarde.geldt ⟨false, true, false⟩ .geen = false ∧ Toegangsvoorwaarde.geldtBv ⟨true, false, false⟩ .geen = false ∧
    Toegangsvoorwaarde.geldtBv ⟨true, false, true⟩ .geen = true ∧ Toegangsvoorwaarde.geldtBv ⟨true, true, false⟩ .gereglementeerdeMarkt = true ∧ Toegangsvoorwaarde.geldtBv ⟨true, true, false⟩ .gereglementeerdeMarkt true = false ∧
    art2_227b_telt .gereglementeerdeMarkt { gekregen := 73 } none true true 80 100 = false ∧ art2_227b_telt .gereglementeerdeMarkt { gekregen := 72, verkocht := some 90 } none true true 80 100 = true ∧
    art2_227b_telt .gereglementeerdeMarkt { h with ingeschreven := false } none true true 80 100 = false ∧
    art2_227b_telt .geen { gekregen := 0, verkocht := some 90 } none true true 80 100 = false ∧ art2_227b_telt .geen { gekregen := 200 } none true true 80 100 = false ∧
    art2_227b_telt .geen { gekregen := 0, verkocht := some 101 } none true true 80 100 = true ∧ art2_227b_telt .geen { gekregen := 0, verkocht := some 90 } (some 85) true true 80 100 = true ∧
    art2_227b_telt .geen { gekregen := 90 } (some 85) true true 95 100 = false ∧ art2_227b_telt .geen { h with ingeschreven := false } (some 85) true true 80 100 = false ∧
    art2_227b_telt .geen { h with ingeschreven := false } none true true 80 100 = true := by cases e <;> decide

/-! ## Hoeveel stemmen (art. 2:228) -/

-- Art. 2:228 lid 1–3 en 6: dezelfde telling als art. 2:118 lid 1–3 en 7, en dezelfde bescherming voor een ouder vruchtgebruik of pand.
attribute [artikel "2:228" 1, artikel "2:228" 2, artikel "2:228" 3, artikel "2:228" 6] Stemmer.stemmen
attribute [artikel "2:228" 6] art2_118_lid7_blijftStemmen

/-- Een stemregeling in de statuten van een bv. -/
@[artikel "2:228" 4, artikel "2:228" 5]
inductive StemregelingBv where
  /-- Lid 4: een andere verdeling. `stemmenPerHouder`; `vanafOprichting`: anders is een besluit tot statutenwijziging nodig, met deze stemming. -/
  | anders (stemmenPerHouder : List Nat) (voorAlleBesluiten vanafOprichting : Bool) (s : Stemming)
  /-- Lid 5: aandelen zonder stem. `heleSoort`: alle aandelen van een soort of aanduiding; `allenOfVooraf`: alle houders stemden in, of het stond voor de uitgifte in de statuten; `zoAangeduid`: de statuten noemen ze stemrechtloos; `metWinst`: zij delen in winst of
  reserves. -/
  | stemrechtloos (heleSoort allenOfVooraf zoAangeduid metWinst : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:228 lid 1, 4 en 5: de regeling mag. Een maximum aan de verschillen kent de bv niet, maar iedere aandeelhouder houdt ten minste één stem, behalve bij stemrechtloze aandelen. -/
@[artikel "2:228" 1, artikel "2:228" 4, artikel "2:228" 5]
def StemregelingBv.toegestaan : StemregelingBv → Bool
  | .anders l voorAlle vanaf s => !l.isEmpty && l.all (1 ≤ ·) && voorAlle && (vanaf || s.eenstemmigVoltallig)
  | .stemrechtloos h a z w => h && a && z && w

/-- **De oprichter van een bv kan zichzelf duizend stemmen geven, die van een nv hooguit zes.** Later veranderen kan alleen als iedereen het wil. Nul stemmen kan alleen met echte stemrechtloze aandelen, en die delen dan altijd in de winst. -/
theorem art2_228_duizend : let s : Stemming := { voor := 100, uitgebracht := 100, vertegenwoordigd := 100, geplaatst := 100 }
    (StemregelingBv.anders [1000, 1] true true s).toegestaan = true ∧ (Stemregeling.anders [1000]).toegestaan 1000 = false ∧ (StemregelingBv.anders [1000, 0] true true s).toegestaan = false ∧ (StemregelingBv.anders [] true true s).toegestaan = false ∧ (StemregelingBv.anders [1000, 1] false true s).toegestaan = false ∧ (StemregelingBv.anders [2, 1] true false s).toegestaan = true ∧
    (StemregelingBv.anders [2, 1] true false { s with voor := 99 }).toegestaan = false ∧ (StemregelingBv.anders [2, 1] true false { s with vertegenwoordigd := 99 }).toegestaan = false ∧ (StemregelingBv.stemrechtloos true true true true).toegestaan = true ∧ (StemregelingBv.stemrechtloos true true true false).toegestaan = false ∧
    (StemregelingBv.stemrechtloos false true true true).toegestaan = false ∧ (StemregelingBv.stemrechtloos true false true true).toegestaan = false ∧ (StemregelingBv.stemrechtloos true true false true).toegestaan = false := by decide

/-- Art. 2:228 lid 5 met lid 2 en 3: het aantal stemmen van een aandeelhouder met gewone en stemrechtloze aandelen: per aandeel (het bedrag, stemrechtloos). Alleen de gewone tellen. -/
@[artikel "2:228" 5, artikel "2:228" 2, artikel "2:228" 3]
def art2_228_stemmen (aandelen : List (Nat × Bool)) (kleinsteAandeel : Nat) : Nat := Stemmer.stemmen { aandelen := (aandelen.filter (!·.2)).map (·.1) } kleinsteAandeel

/-- **Duizend euro aan stemrechtloze aandelen geeft nul stemmen.** Wie er ook een gewoon aandeel bij heeft, stemt alleen daarmee. -/
theorem art2_228_stemloosTelt : art2_228_stemmen [(100000, true)] 100 = 0 ∧ art2_228_stemmen [(100000, true), (100, false)] 100 = 1 ∧ art2_228_stemmen [(1000, false), (100, false)] 100 = 11 := by decide

/-- Een regeling met stemrechtloze aandelen die mag, levert altijd echte aandelen op (art. 2:190). -/
theorem art2_228_stemloosIsAandeel (h a z w : Bool) (m : (StemregelingBv.stemrechtloos h a z w).toegestaan = true) : art2_190_aandeel false w = true := by
  simp only [StemregelingBv.toegestaan, Bool.and_eq_true] at m; simp [art2_190_aandeel, m.2]

/-- **Een aandeel van € 10 telt ook in een bv tien keer zo zwaar als een van € 1**, en eigen aandelen stemmen niet. -/
theorem art2_228_tellen (d : Dag) : Stemmer.stemmen { aandelen := [1000, 100] } 100 = 11 ∧ Stemmer.stemmen { aandelen := [250] } 100 = 2 ∧ Stemmer.stemmen { aandelen := [100], vennootschapOfDochter := true } 100 = 0 ∧ Stemmer.stemmen { aandelen := [100], inGebreke := true } 100 = 0 ∧
    art2_118_lid7_blijftStemmen d (d + 1) = true ∧ art2_118_lid7_blijftStemmen d d = false := by simp [Stemmer.stemmen, art2_118_lid7_blijftStemmen]

/-! ## Besluiten, ook buiten vergadering (art. 2:230 en 2:238) -/

-- Art. 2:230 lid 1–3 luiden als art. 2:120 lid 1–3.
attribute [artikel "2:230" 1] Stemming.volstrekt Stemming.uitslag
attribute [artikel "2:230" 2, artikel "2:230" 3] art2_120_quorum

-- Art. 2:230 lid 4, eerste zin: "Het bestuur van de vennootschap houdt van de genomen besluiten aantekening", zoals art. 2:120 lid 4.
attribute [artikel "2:230" 4] art2_120_lid4_aangetekend

/-- Art. 2:230 lid 4, tweede en derde zin: aandeelhouders en andere vergadergerechtigden zien die in en krijgen een afschrift tegen hooguit de kostprijs. Uitkomst: de hoogste prijs, of `none`. -/
@[artikel "2:230" 4]
def art2_230_lid4_afschrift (p : Vergaderpersoon) (kostprijs : Nat) : Option Nat := if p.vergaderrecht then some kostprijs else none

/-- Hoe de stemmen buiten vergadering op papier komen (art. 2:238 lid 2). -/
@[artikel "2:238" 2]
inductive Stemvastlegging where
  | schriftelijk
  | elektronisch
  /-- Het besluit is schriftelijk of elektronisch vastgelegd "onder vermelding van de wijze waarop ieder der aandeelhouders heeft gestemd". -/
  | besluitMetIedersStem
  | niets
  deriving DecidableEq, Repr

/-- Een besluit van aandeelhouders van een bv zonder vergadering. -/
@[artikel "2:238" 1, artikel "2:238" 2]
structure SchriftelijkBesluitBv where
  /-- Alle vergadergerechtigden vinden het goed dat zo wordt besloten. `elektronisch`: zij zeiden dat elektronisch. -/
  allenVindenWijzeGoed : Bool := true
  instemmingElektronisch : Bool := false
  /-- Lid 1: de statuten sluiten elektronisch instemmen met de wijze uit. -/
  statutenWeigerenElektronischInstemmen : Bool := false
  stemmen : Stemvastlegging := .schriftelijk
  /-- Lid 2: de statuten sluiten elektronisch stemmen uit. -/
  statutenWeigerenElektronischStemmen : Bool := false
  /-- Bestuurders en commissarissen konden vooraf adviseren. -/
  adviesMogelijk : Bool := true
  stemming : Stemming
  /-- Wet of statuten vragen meer dan de volstrekte meerderheid, of een quorum (art. 2:230 lid 1–3); `some b`: daaraan is al dan niet voldaan. -/
  zwaardereEis : Option Bool := none
  /-- Staken de stemmen: de uitkomst van het lot (bij personen) of van een andere oplossing uit de statuten; `none`: die is er niet. -/
  bijStaken : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:238 met 2:230 lid 1: het besluit is genomen: iedereen stemde in met de manier, de stemmen zijn goed vastgelegd, en de meerderheid die nodig is, is voor, of de stemmen staken en het lot of de statuten beslissen voor. -/
@[artikel "2:238" 1, artikel "2:238" 2, artikel "2:230" 1]
def SchriftelijkBesluitBv.genomen (b : SchriftelijkBesluitBv) : Bool :=
  b.allenVindenWijzeGoed && !(b.instemmingElektronisch && b.statutenWeigerenElektronischInstemmen) && b.stemmen != .niets && !(b.stemmen == .elektronisch && b.statutenWeigerenElektronischStemmen) &&
    (match b.stemming.uitslag .anderVoorstel b.bijStaken.isSome with
      | .aangenomen => true
      | .volgensStatuten => b.bijStaken.getD false
      | _ => false) && b.zwaardereEis.getD true

/-- Art. 2:238 lid 2, laatste zin: het genomen besluit is vernietigbaar omdat bestuurders en commissarissen niet vooraf konden adviseren. Het lid noemt zelf geen gevolg; lezing: het is een gebrek in de totstandkoming (art. 2:15 lid 1 onder a). -/
@[artikel "2:238" 2]
def SchriftelijkBesluitBv.vernietigbaar (b : SchriftelijkBesluitBv) : Bool := b.genomen && !b.adviesMogelijk

/-- **Een rondje mail is bij een bv genoeg, ook als er iemand tegen stemt.** Hij moet alleen goedvinden dát er per mail wordt besloten. Bij een nv moet iedereen vóór zijn, en moeten de statuten het toelaten (art. 2:128). -/
theorem art2_238_mail : let b : SchriftelijkBesluitBv := { stemming := { voor := 6, uitgebracht := 10 }, stemmen := .elektronisch, instemmingElektronisch := true }
    b.genomen = true ∧ b.vernietigbaar = false ∧ art2_128_buitenVergadering true false false .elektronisch false = false ∧ ({ b with allenVindenWijzeGoed := false } : SchriftelijkBesluitBv).genomen = false ∧
    ({ b with adviesMogelijk := false } : SchriftelijkBesluitBv).genomen = true ∧ ({ b with adviesMogelijk := false } : SchriftelijkBesluitBv).vernietigbaar = true ∧ ({ b with stemmen := .niets } : SchriftelijkBesluitBv).genomen = false ∧
    ({ b with stemming := { voor := 5, uitgebracht := 10 } } : SchriftelijkBesluitBv).genomen = false ∧ ({ b with zwaardereEis := some false } : SchriftelijkBesluitBv).genomen = false ∧ ({ b with zwaardereEis := some true } : SchriftelijkBesluitBv).genomen = true ∧
    ({ b with stemming := { voor := 5, uitgebracht := 10 }, bijStaken := some true } : SchriftelijkBesluitBv).genomen = true ∧ ({ b with stemming := { voor := 5, uitgebracht := 10 }, bijStaken := some false } : SchriftelijkBesluitBv).genomen = false ∧
    ({ b with stemming := { voor := 4, uitgebracht := 10 }, bijStaken := some true } : SchriftelijkBesluitBv).genomen = false := by decide

/-- **Verbieden de statuten alleen het instemmen per mail, dan mag het stemmen zelf nog wel per mail**, en omgekeerd. Schrijft iemand op wat ieder stemde, dan is dat altijd genoeg. -/
theorem art2_238_tweeUitsluitingen : let b : SchriftelijkBesluitBv := { stemming := { voor := 6, uitgebracht := 10 } }
    ({ b with statutenWeigerenElektronischInstemmen := true, stemmen := .elektronisch } : SchriftelijkBesluitBv).genomen = true ∧ ({ b with statutenWeigerenElektronischInstemmen := true, instemmingElektronisch := true } : SchriftelijkBesluitBv).genomen = false ∧
    ({ b with statutenWeigerenElektronischStemmen := true, instemmingElektronisch := true } : SchriftelijkBesluitBv).genomen = true ∧ ({ b with statutenWeigerenElektronischStemmen := true, stemmen := .elektronisch } : SchriftelijkBesluitBv).genomen = false ∧
    ({ b with statutenWeigerenElektronischStemmen := true, stemmen := .besluitMetIedersStem } : SchriftelijkBesluitBv).genomen = true := by decide

/-- **Bij gelijke stemmen is een voorstel ook in een bv van de baan.** De notulen liggen klaar voor iedereen met vergaderrecht, ook voor een certificaathouder. -/
theorem art2_230_staken : Stemming.uitslag { voor := 5, uitgebracht := 10 } .anderVoorstel false = .verworpen ∧ Stemming.uitslag { voor := 5, uitgebracht := 10 } .verkiezingVanPersonen false = .loting ∧ art2_120_quorum none 1 false false false = true ∧ art2_120_quorum (some 50) 49 false false false = false ∧
    art2_230_lid4_afschrift (.certificaathouder true) 15 = some 15 ∧ art2_230_lid4_afschrift (.certificaathouder false) 15 = none ∧ art2_230_lid4_afschrift .buitenstaander 15 = none ∧ art2_120_lid4_aangetekend [1, 2] [1] = false ∧ art2_120_lid4_aangetekend [1, 2] [2, 1] = true := by decide

/-! ## De statuten wijzigen (art. 2:231–2:237) -/

-- Art. 2:231 lid 1–3, 2:231a, 2:232, 2:236 en 2:237 luiden als art. 2:121, 2:121a, 2:122, 2:126 en 2:127.
attribute [artikel "2:231" 1, artikel "2:231" 2, artikel "2:231" 3] Statutenwijziging.aangenomen
attribute [artikel "2:231a" 1, artikel "2:231a" 2] art2_121a_aangenomen
-- Art. 2:232 beschermt alleen "een ander dan … aandeelhouders als zodanig"; voor een soort aandelen geldt art. 2:231 lid 4.
attribute [artikel "2:232"] art2_122_rechtVervalt
attribute [artikel "2:236"] Wijzigingsakte.compleet
attribute [artikel "2:234" 2] art2_124_lid2_magVerlijden

/-- Een onderwerp waarvoor de wet meer vraagt dan een gewoon besluit tot statutenwijziging (art. 2:231 lid 4: "onverminderd het vereiste van instemming waar dit uit de wet voortvloeit"). -/
@[artikel "2:226" 2, artikel "2:227" 4, artikel "2:228" 4, artikel "2:231" 4]
inductive Wijzigingsonderwerp where
  /-- Een vergaderplaats buiten Nederland; `allen`: alle vergadergerechtigden stemden in. -/
  | plaatsBuitenNederland (allen : Bool)
  /-- Een andere verdeling van de stemmen (art. 2:228 lid 4). Een soort stemrechtloos maken gaat volgens lid 5, met instemming van alle houders van die soort: `andereInstemming`. -/
  | stemrecht
  /-- Vergaderrecht van certificaathouders, vruchtgebruikers of pandhouders. -/
  | vergaderrecht (stemtIn voorbehouden : Bool)
  /-- Een andere bepaling die instemming vraagt, zoals art. 2:192 lid 1, 2:195 lid 3 of 2:216 lid 8; `gegeven`: ieder die moet instemmen, deed dat. -/
  | andereInstemming (gegeven : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:226 lid 2, 2:227 lid 4 en 2:228 lid 4: aan die eis is met deze stemming voldaan. -/
@[artikel "2:226" 2, artikel "2:227" 4, artikel "2:228" 4, artikel "2:231" 4]
def Wijzigingsonderwerp.inOrde (w : Wijzigingsonderwerp) (s : Stemming) : Bool := match w with
  | .plaatsBuitenNederland allen => art2_226_buitenland s allen
  | .stemrecht => s.eenstemmigVoltallig
  | .vergaderrecht i v => art2_227_lid4_afnemen i v
  | .andereInstemming g => g

/-- Een statutenwijziging in een bv. -/
@[artikel "2:231" 4, artikel "2:234" 1, artikel "2:234" 4]
structure StatutenwijzigingBv where
  /-- Besluit, akte, kapitaal, faillissement en neerlegging, als bij de nv. `notarieelInNederlands`: een notariële akte die in het Nederlands is. -/
  akte : Wijzigingsakte
  /-- Een notariële akte in het Engels. -/
  notarieelInEngels : Bool := false
  /-- De akte van oprichting; lid 4 vraagt een elektronische akte in het Engels. -/
  oprichting : OprichtingsakteBv := {}
  /-- De taal van de statuten is na de oprichting veranderd. -/
  taalGewijzigd : Bool := false
  onderwerpen : List Wijzigingsonderwerp := []
  /-- Per soort of aanduiding aan wier rechten het besluit "specifiek afbreuk doet": die groep keurde goed, of de wijziging was bij de toekenning uitdrukkelijk voorbehouden. -/
  benadeeldeGroepen : List Bool := []
  /-- Een onderdeel van een omzetting in een andere rechtsvorm; dan geldt art. 2:231 lid 4 niet (art. 2:181 lid 5). -/
  bijOmzetting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:234 lid 4: de akte mag in het Engels: de bv is opgericht bij een elektronische notariële akte die volgens art. 2:176 lid 2 in het Engels is verleden, en de taal van de statuten is nooit gewijzigd. -/
@[artikel "2:234" 4]
def StatutenwijzigingBv.engelsMag (w : StatutenwijzigingBv) : Bool := w.oprichting.elektronischeAkte && w.oprichting.taal == .engels && !w.taalGewijzigd

/-- Art. 2:231 lid 4, 2:181 lid 5, 2:234 lid 1 en 4 en 2:237: de wijziging is van kracht. -/
@[artikel "2:231" 4, artikel "2:181" 5, artikel "2:234" 1, artikel "2:234" 4, artikel "2:237"]
def StatutenwijzigingBv.werkt (w : StatutenwijzigingBv) : Bool :=
  ({ w.akte with notarieelInNederlands := w.akte.notarieelInNederlands || (w.notarieelInEngels && w.engelsMag) } : Wijzigingsakte).werkt && (w.bijOmzetting || w.benadeeldeGroepen.all id) && w.onderwerpen.all (·.inOrde w.akte.besluit.stemming)

-- Art. 2:233 lid 2 met 2:224 lid 2 (`art2_233_kanBesluiten`) staat in `BvVermogen.lean`, omdat art. 2:208 lid 5 er ook mee rekent.

/-- **Pakt de meerderheid van een bv de rechten van één soort aandelen af, dan moet die soort zelf ja zeggen.** Titel 4 kent zo'n algemene regel voor de nv niet. Bij een omzetting geldt hij niet; dan is er schadeloosstelling. -/
theorem art2_231_soort : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }; let w : StatutenwijzigingBv := { akte := { besluit := { stemming := s } } }
    w.werkt = true ∧ ({ w with benadeeldeGroepen := [true, false] } : StatutenwijzigingBv).werkt = false ∧ w.akte.werkt = true ∧ ({ w with benadeeldeGroepen := [true, false], bijOmzetting := true } : StatutenwijzigingBv).werkt = true ∧ ({ w with benadeeldeGroepen := [true] } : StatutenwijzigingBv).werkt = true ∧
    ({ w with akte := { w.akte with besluit := { stemming := { s with voor := 5 } } } } : StatutenwijzigingBv).werkt = false ∧ ({ w with akte := { w.akte with faillissement := some false } } : StatutenwijzigingBv).werkt = false ∧ ({ w with akte := { w.akte with besluit := { stemming := s, uitgesloten := true } } } : StatutenwijzigingBv).werkt = false := by decide

/-- **Een bv die in het Engels is geboren, mag in het Engels blijven wijzigen**, tot haar statuten één keer in het Nederlands zijn gezet. Een gewone bv moet het in het Nederlands doen, bij de notaris. -/
theorem art2_234_engels : let w : StatutenwijzigingBv := { akte := { besluit := { stemming := { voor := 6, uitgebracht := 10 } }, notarieelInNederlands := false } }
    let engels : OprichtingsakteBv := { elektronischeAkte := true, taal := .engels }
    w.werkt = false ∧ ({ w with notarieelInEngels := true } : StatutenwijzigingBv).werkt = false ∧ ({ w with oprichting := engels } : StatutenwijzigingBv).werkt = false ∧ ({ w with notarieelInEngels := true, oprichting := engels } : StatutenwijzigingBv).werkt = true ∧
    ({ w with notarieelInEngels := true, oprichting := engels, taalGewijzigd := true } : StatutenwijzigingBv).werkt = false ∧ ({ w with notarieelInEngels := true, oprichting := { elektronischeAkte := true } } : StatutenwijzigingBv).werkt = false ∧
    ({ w with notarieelInEngels := true, oprichting := { taal := .engels } } : StatutenwijzigingBv).werkt = false := by decide

/-- **Een gewone meerderheid kan de vergadering van een bv niet naar Antwerpen verplaatsen of iemand zijn stem afnemen.** De statuten wijzigen lukt dan pas als de extra eis van de wet is vervuld. -/
theorem art2_231_onverminderd : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }; let allen : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 100, geplaatst := 100 }
    let w (s : Stemming) (o : Wijzigingsonderwerp) : StatutenwijzigingBv := { akte := { besluit := { stemming := s } }, onderwerpen := [o] }
    (w s (.plaatsBuitenNederland true)).werkt = false ∧ (w allen (.plaatsBuitenNederland true)).werkt = true ∧ (w allen (.plaatsBuitenNederland false)).werkt = false ∧ (w s .stemrecht).werkt = false ∧ (w allen .stemrecht).werkt = true ∧
    (w s (.vergaderrecht false false)).werkt = false ∧ (w s (.vergaderrecht false true)).werkt = true ∧ (w s (.vergaderrecht true false)).werkt = true ∧ (w allen (.andereInstemming false)).werkt = false ∧ (w s (.andereInstemming true)).werkt = true := by decide

/-- **Een voorstel dat niet op kantoor lag, kan bij een bv nog als iedereen dat goedvindt.** Het recht dat de statuten aan een buitenstaander geven, vervalt niet zonder diens ja. -/
theorem art2_233_kantoor (a : Bool) : let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }
    art2_233_kanBesluiten {} false false = true ∧ art2_233_kanBesluiten { gemeld := false } true a = a ∧ art2_233_kanBesluiten { woordelijk := false } false true = false ∧
    art2_233_kanBesluiten { tegelijkNeergelegd := false } false true = false ∧ art2_233_kanBesluiten { inzageAnderen := false } false true = false ∧ art2_233_kanBesluiten { gratisAfschrift := false } false a = true ∧
    art2_122_rechtVervalt false false false = false ∧ art2_124_lid2_magVerlijden .bestuur false = true ∧ art2_121a_aangenomen false s 1 [] = false ∧ art2_121a_aangenomen true s 1 [] = true ∧
    Wijzigingsakte.compleet { besluit := { stemming := s }, kapitaalGewijzigd := some false, neergelegd := true } = false ∧ Wijzigingsakte.compleet { besluit := { stemming := s } } = false := by cases a <;> decide

-- Art. 2:234 lid 3: wordt het maatschappelijk kapitaal gewijzigd, dan noemt de akte het geplaatste deel (art. 2:124 lid 3).
attribute [artikel "2:234" 3] Wijzigingsakte.compleet

end Wetgeving.BurgerlijkWetboek
