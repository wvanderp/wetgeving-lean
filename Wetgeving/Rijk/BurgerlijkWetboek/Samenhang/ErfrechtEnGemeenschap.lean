import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkseVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.TestamentairBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Vereffening

/-!
# Samenhang: Boek 1 en Boek 3 van het Burgerlijk Wetboek met het erfrecht van Boek 4

Waar het huwelijksvermogensrecht, de woonplaats, de gemeenschap en het vruchtgebruik naar Boek 4 verwijzen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Wat iemand krachtens de wettelijke rechten van Boek 4 krijgt, valt buiten zijn volgende huwelijk, ook als de voorwaarden erfenissen wel laten meedelen**; een gewone erfenis volgt dan de voorwaarden (art. 1:94 lid 2 onder c en lid 4). De
erflater kan die rechten niet uitsluiten (art. 4:41). -/
theorem art1_94_wettelijkeRechten (c : Clausule) (k v : Bool) : (⟨.pensioenOfBoek4, c, k⟩ : Huwelijksgoed).inGemeenschap v = false ∧ (⟨.erfenisOfGift, .geen, false⟩ : Huwelijksgoed).inGemeenschap true = true ∧
    WettelijkRecht.vruchtgebruik.uitTeSluiten = false := by cases k <;> exact ⟨rfl, rfl, rfl⟩

/-- **Alleen het vruchtgebruik dat de langstlevende bij een overdracht houdt, geeft stemrecht op aandelen**: art. 3:219 noemt art. 4:19 en 4:21, en dat zijn precies de gevallen waarin de ouder of stiefouder nog leeft. Voor het
verzorgingsvruchtgebruik van art. 4:29 en 4:30 geldt de gewone regel: de hoofdgerechtigde stemt. -/
theorem art3_219_wilsrechten (v : Verdelingsschuldenaar) (p : Overdrachtsplichtige) (houdt : Bool) (h : v.overdracht = some (p, houdt)) :
    (Vruchtgebruikhandeling.stemmen houdt).bevoegd = (match v with | .ouderLeeft _ | .stiefouderLeeft => true | _ => false) := by
  have e (b : Bool) : (Vruchtgebruikhandeling.stemmen b).bevoegd = b := by cases b <;> rfl
  rw [e]
  exact art4_21_vruchtgebruikBijLeven v p houdt h

/-- **Loopt naast curatele een testamentair bewind, dan kan één kantonrechter beide doen** (art. 1:12 lid 4). Dat bewind geldt vanaf de sterfdag; zonder aanwijzing blijven er twee rechters: de ene
naar de woonplaats van de betrokkene, de andere naar die van de bewindvoerder. -/
theorem art1_12_testamentairBewind (sterfdag : Dag) (p : Woonpersoon) (b : Plaats) (h : p.bewindvoerder = some b) :
    let bewind := art4_153_inWerking sterfdag none sterfdag
    p.woonplaats (.bevoegdeRechterAnderBewind true bewind true) = p.woonplaats .bevoegdeRechterBescherming ∧ p.woonplaats (.bevoegdeRechterAnderBewind true bewind false) = some b := by
  simp [art4_153_inWerking, art1_12_lid4_eenRechter, Woonpersoon.woonplaats, h]

/-- **Doet de weduwnaar afstand van de gemeenschap, dan moet hij dat binnen drie maanden doen, net als bij de verdeling ongedaan maken** (art. 1:104 en 4:18): beide termijnen beginnen bij hetzelfde overlijden. Alleen op de tweede past de Algemene
termijnenwet hier een weekend toe; valt de laatste dag op een werkdag, dan eindigen zij samen. -/
theorem art1_104_art4_18 : let d := Datum.nr ⟨2026, 2, 3⟩
    ({ einde := .overlijden d, ingeschreven := d } : Afstand).uiterlijk = Datum.nr ⟨2026, 5, 3⟩ ∧ ({ overleden := d, verklaring := d, ingeschreven := d } : Ongedaanmaking).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) ∧
    ({ einde := .overlijden (d + 1), ingeschreven := d } : Afstand).uiterlijk = Datum.nr ⟨2026, 5, 4⟩ ∧ ({ overleden := d + 1, verklaring := d, ingeschreven := d } : Ongedaanmaking).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) := by decide +kernel

/-- Een verkrijging op grond van Boek 4, voor de derde zin van art. 1:133 lid 2. -/
@[artikel "1:133" 2]
inductive Boek4verkrijging where
  /-- Art. 4:28: zes maanden blijven wonen. -/
  | blijvenWonen
  /-- Art. 4:29 en 4:30: het recht op vestiging van vruchtgebruik, of dat vruchtgebruik zelf, en wat daarvoor volgens art. 4:34 van begiftigden komt. -/
  | vruchtgebruik
  /-- Art. 4:35 en 4:36. -/
  | somIneens
  /-- Art. 4:38: de overdracht van goederen of aandelen van een bedrijf. -/
  | bedrijfsovername
  /-- Art. 4:63 tot en met 4:92. -/
  | legitieme
  /-- Art. 4:126 lid 1 en lid 2, onderdelen a tot en met c. -/
  | bijDode (g : GiftBijDode)
  deriving DecidableEq, Repr

/-- Art. 1:133 lid 2, derde zin: valt zij buiten de verplichting tot verrekening? Genoemd zijn art. 4:29, 4:30, 4:34, 4:35, 4:36, 4:38, 4:63 tot en met 4:92 en 4:126 lid 1 en lid 2 onder a en c. Een uitkering uit een sommenverzekering (lid 2 onder b) staat er niet bij; die valt er alleen buiten als zij een gift is (tweede zin). Een beding tegen een redelijke prestatie, of dat niet door het overlijden wordt toegepast, valt niet onder art. 4:126. -/
@[artikel "1:133" 2]
def Boek4verkrijging.buitenVerrekening : Boek4verkrijging → Bool
  | .blijvenWonen => false
  | .vruchtgebruik | .somIneens | .bedrijfsovername | .legitieme => true
  | .bijDode (.verzekering isGift _) => isGift
  | .bijDode g => g.alsLegaat false

/-- **Kreeg een onterfde dochter haar legitieme, dan hoeft zij die niet met haar man te delen**, ook al spraken zij af om alles te verrekenen. Een polis die geen gift was, moet wel worden verrekend. -/
theorem art1_133_legitieme (w : Nat) (d r : Bool) : let post (v : Boek4verkrijging) : Vermogenspost := { waarde := w, erfenisGiftOfBoek4 := v.buitenVerrekening }
    teVerrekenen [post .legitieme, post .vruchtgebruik, post .somIneens, post .bedrijfsovername, post (.bijDode (.verblijvingsbeding false r)), post (.bijDode .omzetting), post (.bijDode .gift), post (.bijDode (.verzekering true d))] = 0 ∧ teVerrekenen [post (.bijDode (.verzekering false d))] = w ∧ teVerrekenen [post (.bijDode (.verblijvingsbeding true r d))] = w := by
  simp [teVerrekenen, Vermogenspost.telt, Boek4verkrijging.buitenVerrekening, GiftBijDode.alsLegaat]

/-- **Het half jaar blijven wonen (art. 4:28) staat niet in het rijtje van art. 1:133 lid 2**, het vruchtgebruik van de woning (art. 4:29) wel. -/
theorem art1_133_blijvenWonen (w : Nat) : let post (v : Boek4verkrijging) : Vermogenspost := { waarde := w, erfenisGiftOfBoek4 := v.buitenVerrekening }
    teVerrekenen [post .blijvenWonen, post .vruchtgebruik] = w := by simp [teVerrekenen, Vermogenspost.telt, Boek4verkrijging.buitenVerrekening]

/-- Een bewind buiten het erfrecht dat de regels van titel 5, afdeling 7 van Boek 4 leent (art. 3:168 lid 5 en 3:221 lid 3). -/
@[artikel "3:168" 5, artikel "3:221" 3]
inductive Geleendbewind where
  /-- Door de kantonrechter over gemeenschappelijke goederen (art. 3:168 lid 2). -/
  | gemeenschap
  /-- Door de rechtbank over het vruchtgebruik (art. 3:221 lid 1 en 2). -/
  | vruchtgebruik
  deriving DecidableEq, Repr

/-- Welke artikelleden van Boek 4 overeenkomstig gelden: art. 154, 157 tot en met 166, 168, 172, 173 en 174; bij vruchtgebruik ook art. 170 en 177 lid 1. Bij een gemeenschap "voor zover de kantonrechter niet anders heeft bepaald". -/
@[artikel "3:168" 5, artikel "3:221" 3]
def Geleendbewind.geldt (g : Geleendbewind) (artikelnummer lid : Nat) (andersBepaald : Bool := false) : Bool := !andersBepaald &&
  ([154, 168, 172, 173, 174].contains artikelnummer || (decide (157 ≤ artikelnummer) && decide (artikelnummer ≤ 166)) || (g == .vruchtgebruik && (artikelnummer == 170 || (artikelnummer == 177 && lid == 1))))

/-- De beloning van art. 4:159, die de kantonrechter hier "ook op grond van bijzondere omstandigheden" anders kan regelen, dus niet alleen bij onvoorziene. -/
@[artikel "3:168" 5, artikel "3:221" 3]
def geleendBewindsloon (vermogenEindJaar : Nat) (kantonrechter : Option Beloningsbeslissing) (bijzondereOmstandigheden : Bool) (eindJaar : Dag := 0) : Nat :=
  bewindvoerdersloon vermogenEindJaar none (kantonrechter.map fun b => { b with onvoorzieneOmstandigheden := b.onvoorzieneOmstandigheden || bijzondereOmstandigheden }) eindJaar

/-- Moet de bewindvoerder zekerheid stellen? Bij een testamentair bewind alleen als dat bij de instelling is bepaald (art. 4:160 lid 1); hier kan de kantonrechter het "te allen tijde" bevelen. -/
@[artikel "3:168" 5, artikel "3:221" 3]
def geleendBewindZekerheid (bijInstelling bevelKantonrechter : Bool) : Bool := (art4_160_begin true bijInstelling "").contains .zekerheid || bevelKantonrechter

/-- Hoe het bewind wordt opgeheven: door een gezamenlijk besluit, of door de rechter op verzoek van een deelgenoot, of van de vruchtgebruiker of de hoofdgerechtigde. -/
@[artikel "3:168" 5, artikel "3:221" 3]
def geleendBewindOpgeheven (gezamenlijkBesluit verzoekVanEenHunner rechterHeftOp : Bool) : Bool := gezamenlijkBesluit || (verzoekVanEenHunner && rechterHeftOp)

/-- **Staat een vakantiehuis van drie zussen onder bewind, dan gelden de regels van het testamentaire bewind, maar niet alle**: het loon is ook een procent, de rechter mag er makkelijker van afwijken en altijd om zekerheid vragen, en de zussen kunnen het samen beëindigen. Alleen bij vruchtgebruik eindigt het
door het verstrijken van een termijn volgens art. 4:177 lid 1 en geldt art. 4:170 over het verdelen van een gemeenschap. -/
theorem art3_168_vakantiehuis (v : Nat) (w : Bool) : geleendBewindsloon v none w = eenPercent v ∧ geleendBewindsloon 100000 (some { bedrag := 5000, onvoorzieneOmstandigheden := false }) true = 5000 ∧ bewindvoerdersloon 100000 none (some { bedrag := 5000, onvoorzieneOmstandigheden := false }) = 1000 ∧
    geleendBewindZekerheid false true = true ∧ geleendBewindZekerheid false false = false ∧ geleendBewindZekerheid true false = true ∧ geleendBewindOpgeheven true false false = true ∧ geleendBewindOpgeheven false true true = true ∧ geleendBewindOpgeheven false false true = false ∧
    ((List.range 30).map (· + 153)).filter (Geleendbewind.gemeenschap.geldt · 1) = [154, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 173, 174] ∧
    ((List.range 30).map (· + 153)).filter (fun a => Geleendbewind.vruchtgebruik.geldt a 1 && !Geleendbewind.gemeenschap.geldt a 1) = [170, 177] ∧ Geleendbewind.vruchtgebruik.geldt 177 2 = false ∧ Geleendbewind.gemeenschap.geldt 159 1 true = false := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
