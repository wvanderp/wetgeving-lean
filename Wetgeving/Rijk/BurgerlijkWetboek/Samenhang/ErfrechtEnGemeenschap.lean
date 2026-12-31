import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkseVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.TestamentairBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Vereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht

/-!
# Samenhang: Boek 1 en Boek 3 van het Burgerlijk Wetboek met het erfrecht van Boek 4

Waar het huwelijksvermogensrecht, de woonplaats, de gemeenschap en het vruchtgebruik naar Boek 4 verwijzen. Ook staan hier het bestuur dat een echtgenoot aan de ander overlaat (art. 1:90 lid 3, met de opdracht van Boek 7) en de opheffing van
de gemeenschap bij huwelijkse voorwaarden (art. 1:99 met 1:120).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Wat iemand krachtens de wettelijke rechten van Boek 4 krijgt, valt buiten zijn volgende huwelijk, ook als de voorwaarden erfenissen wel laten meedelen**; een gewone erfenis volgt dan de voorwaarden (art. 1:94 lid 2 onder c en lid 4). De
erflater kan die rechten niet uitsluiten (art. 4:41). -/
theorem art1_94_wettelijkeRechten (c : Clausule) (v : Bool) : (⟨.krachtensBoek4 29, c⟩ : Huwelijksgoed).inGemeenschap v = false ∧ (⟨.erfenisOfGift, .geen⟩ : Huwelijksgoed).inGemeenschap true = true ∧
    WettelijkRecht.vruchtgebruik.uitTeSluiten = false := by cases c <;> exact ⟨rfl, rfl, rfl⟩

/-- **Heffen echtgenoten de gemeenschap op bij huwelijkse voorwaarden, dan geldt tegenover een derde hetzelfde als voor elke andere bepaling in die voorwaarden**: wie van niets wist, merkt er niets van tot zij veertien dagen in het register staan
(art. 1:99 lid 1 onder g en 1:120 lid 2). -/
theorem art1_99_opheffingBijVoorwaarden (v : HuwelijkseVoorwaarden) (g : v.geldig = true) (t : v.vooraf = false) (onkundig : Bool) (op : Dag) :
    (Gemeenschapseinde.huwelijkseVoorwaarden v.werktVanaf).tegenDerde onkundig v.ingeschreven op = v.tegenDerde onkundig op ∧ (Gemeenschapseinde.huwelijkseVoorwaarden v.werktVanaf).ontbondenOp = v.werktVanaf := by
  refine ⟨?_, rfl⟩
  simp [Gemeenschapseinde.tegenDerde, Gemeenschapseinde.ontbondenOp, HuwelijkseVoorwaarden.tegenDerde, g, t]
  rfl

/-- Art. 1:90 lid 3 en 1:91 lid 2: laat een echtgenoot zijn bestuur aan de ander over, of draagt de rechtbank het op, dan zijn "de bepalingen omtrent opdracht van overeenkomstige toepassing", hier de verantwoording van art. 7:403 lid 2, "met inachtneming
van de aard van de huwelijksverhouding en de aard der goederen" (`aardVerzetZich`). -/
@[artikel "1:90" 3, artikel "1:91" 2, artikel "7:403" 2]
def art1_90_lid3_verantwoording (aardVerzetZich verantwoordingGedaan geldUitgegevenOfOntvangen rekeningGedaan : Bool) : Bool :=
  aardVerzetZich || art7_403_lid2_verantwoording verantwoordingGedaan geldUitgegevenOfOntvangen rekeningGedaan

/-- **Wie de effecten van zijn echtgenoot beheert, moet zeggen wat hij heeft gedaan en wat het heeft gekost**, zoals elke opdrachtnemer; voor de boodschappen verzet de aard van het huwelijk zich daartegen. -/
theorem art1_90_lid3_effecten (v g r : Bool) :
    art1_90_lid3_verantwoording false true true false = false ∧ art1_90_lid3_verantwoording false v g r = art7_403_lid2_verantwoording v g r ∧ art1_90_lid3_verantwoording true v g r = true := by
  simp [art1_90_lid3_verantwoording, art7_403_lid2_verantwoording]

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
    ({ einde := .overlijden d, bekendMetOverlijden := some d, ingeschreven := d } : Afstand).uiterlijk = some (Datum.nr ⟨2026, 5, 3⟩) ∧ ({ overleden := d, verklaring := d, ingeschreven := d } : Ongedaanmaking).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) ∧
    ({ einde := .overlijden (d + 1), bekendMetOverlijden := some (d + 1), ingeschreven := d } : Afstand).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) ∧ ({ overleden := d + 1, verklaring := d, ingeschreven := d } : Ongedaanmaking).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) := by decide +kernel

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

/-- Wat voor vermogen het is voor art. 1:133 lid 2 en 1:134. Een gift die pas na het overlijden wordt uitgevoerd en een begunstiging die een gift is, zijn ook "gift", dus de gever kan verrekening ervan uitsluiten; bij de andere rechten kan dat niet. -/
@[artikel "1:133" 2, artikel "1:134"]
def Boek4verkrijging.herkomst (v : Boek4verkrijging) : Vermogensherkomst :=
  if !v.buitenVerrekening then .gewoon else match v with
    | .bijDode .gift | .bijDode (.verzekering ..) => .erfenisOfGift
    | _ => .rechtUitBoek4

/-- Hoe art. 1:94 lid 2 dezelfde verkrijging ziet, als zij tijdens de gemeenschap is gedaan. Een begunstiging die een gift is, valt onder a; een beding tegen een redelijke prestatie is een gewone verkrijging tegen betaling. -/
@[artikel "1:94" 2]
def Boek4verkrijging.alsVerkrijging : Boek4verkrijging → Verkrijging
  | .blijvenWonen => .krachtensBoek4 28
  | .vruchtgebruik => .krachtensBoek4 29
  | .somIneens => .krachtensBoek4 35
  | .bedrijfsovername => .krachtensBoek4 38
  | .legitieme => .krachtensBoek4 63
  | .bijDode .gift => .krachtensBoek4 126 1
  | .bijDode .omzetting => .krachtensBoek4 126 2 (some 'c')
  | .bijDode (.verblijvingsbeding t w d) => if (GiftBijDode.verblijvingsbeding t w d).alsLegaat false then .krachtensBoek4 126 2 (some 'a') else .tijdensTegenBetaling 0 1
  | .bijDode (.verzekering isGift _) => if isGift then .erfenisOfGift else .tijdensAnders

/-- **Wat niet hoeft te worden verrekend, valt ook buiten de wettelijke gemeenschap, en omgekeerd**: art. 1:94 lid 2 en 1:133 lid 2 noemen dezelfde artikelen van Boek 4. Het half jaar blijven wonen en een verzekering die geen gift is, staan bij geen
van beide. -/
theorem art1_94_zoalsArt1_133 (v : Boek4verkrijging) : (⟨v.alsVerkrijging, .geen⟩ : Huwelijksgoed).inGemeenschap = !v.buitenVerrekening := by
  rcases v with _ | _ | _ | _ | _ | g <;> try decide
  rcases g with _ | ⟨t, w, d⟩ | ⟨b, d⟩ | _ <;> try decide
  · cases t <;> cases w <;> cases d <;> decide
  · cases b <;> cases d <;> decide

/-- **Kreeg een onterfde dochter haar legitieme, dan hoeft zij die niet met haar man te delen**, ook al spraken zij af om alles te verrekenen. Een polis die geen gift was, moet wel worden verrekend. -/
theorem art1_133_legitieme (w : Nat) (d r : Bool) : let post (v : Boek4verkrijging) : Vermogenspost := { waarde := w, herkomst := v.herkomst }
    teVerrekenen {} [post .legitieme, post .vruchtgebruik, post .somIneens, post .bedrijfsovername, post (.bijDode (.verblijvingsbeding false r)), post (.bijDode .omzetting), post (.bijDode .gift), post (.bijDode (.verzekering true d))] = 0 ∧ teVerrekenen {} [post (.bijDode (.verzekering false d))] = w ∧
    teVerrekenen {} [post (.bijDode (.verblijvingsbeding true r d))] = w ∧ teVerrekenen {} [post (.bijDode (.verblijvingsbeding false r false))] = w := by
  cases d <;> simp [teVerrekenen, Vermogenspost.teVerrekenenDeel, Verrekenbeding.afdelingGeldt, Verrekenbeding.omvat, Vermogenspost.telt, Boek4verkrijging.herkomst, Boek4verkrijging.buitenVerrekening, GiftBijDode.alsLegaat]

/-- **Nemen de voorwaarden alles mee, dan kan een vader zijn schenking buiten de verrekening houden, maar niet de legitieme die zijn dochter opeist** (art. 1:134). -/
theorem art1_134_legitieme (w : Nat) :
    let post (v : Boek4verkrijging) : Vermogenspost := { waarde := w, herkomst := v.herkomst, volgensVoorwaarden := some true, uitgeslotenDoorGever := true }
    teVerrekenen {} [post (.bijDode .gift)] = 0 ∧ teVerrekenen {} [post .legitieme] = w ∧ teVerrekenen {} [post .vruchtgebruik] = w := by
  simp [teVerrekenen, Vermogenspost.teVerrekenenDeel, Verrekenbeding.afdelingGeldt, Verrekenbeding.omvat, Vermogenspost.telt, Boek4verkrijging.herkomst, Boek4verkrijging.buitenVerrekening, GiftBijDode.alsLegaat, Vermogensherkomst.uitTeSluiten]

/-- **Het half jaar blijven wonen (art. 4:28) staat niet in het rijtje van art. 1:133 lid 2**, het vruchtgebruik van de woning (art. 4:29) wel. -/
theorem art1_133_blijvenWonen (w : Nat) : let post (v : Boek4verkrijging) : Vermogenspost := { waarde := w, herkomst := v.herkomst }
    teVerrekenen {} [post .blijvenWonen, post .vruchtgebruik] = w := by simp [teVerrekenen, Vermogenspost.teVerrekenenDeel, Verrekenbeding.afdelingGeldt, Verrekenbeding.omvat, Vermogenspost.telt, Boek4verkrijging.herkomst, Boek4verkrijging.buitenVerrekening]

/-- Een bewind buiten het erfrecht dat de regels van titel 5, afdeling 7 van Boek 4 leent (art. 3:168 lid 5 en 3:221 lid 3). -/
@[artikel "3:168" 5, artikel "3:221" 3]
inductive Geleendbewind where
  /-- Door de kantonrechter over gemeenschappelijke goederen (art. 3:168 lid 2). -/
  | gemeenschap
  /-- Door de rechtbank over het vruchtgebruik (art. 3:221 lid 1 en 2). -/
  | vruchtgebruik
  deriving DecidableEq, Repr

/-- Welke artikelleden van Boek 4 overeenkomstig gelden: art. 154, 157 tot en met 166, 168, 172, 173 en 174; bij vruchtgebruik ook art. 170 en 177 lid 1. Bij een gemeenschap "voor zover de kantonrechter niet anders heeft bepaald" (`andersBepaald`).
Bij vruchtgebruik gelden zij "voor het overige", na de zin over de voorschriften van de rechtbank (art. 3:221 lid 3). Leeskeuze: die voorschriften gaan dus voor. Andere lezing: zij komen alleen naast de artikelen, omdat het voorbehoud van art. 3:168 lid 5 hier ontbreekt. -/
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

/-- Art. 3:168 lid 5, slot: staan de goederen nog onder het bewind dat de kantonrechter in zijn regeling instelde? Een ander dan een deelgenoot kan de opheffing niet verzoeken. -/
@[artikel "3:168" 5]
def Deelgenootschap.nogOnderBewind (g : Deelgenootschap) (r : Beheersregeling) (gezamenlijkBesluit : Bool) (verzoeker : Option String) (rechterHeftOp : Bool) : Bool := r.onderBewind && !geleendBewindOpgeheven gezamenlijkBesluit (verzoeker.any g.isDeelgenoot) rechterHeftOp

/-- **Eén zus kan de kantonrechter vragen het bewind op te heffen, een buurman niet; samen hebben zij de rechter niet nodig.** Bij een afspraak zonder de rechter is er geen bewind. -/
theorem art3_168_bewindOpheffen (i : Regelingsinhoud) : let nog := voorbeeldBoedel.nogOnderBewind (.kantonrechter i true)
    nog false none false = true ∧ nog false none true = true ∧ nog false (some "A") true = false ∧ nog false (some "A") false = true ∧ nog false (some "buurman") true = true ∧ nog true none false = false ∧ voorbeeldBoedel.nogOnderBewind (.kantonrechter i false) false none false = false ∧
    voorbeeldBoedel.nogOnderBewind (.overeenkomst i) false none false = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Staat een vakantiehuis van drie zussen onder bewind, dan gelden de regels van het testamentaire bewind, maar niet alle**: het loon is ook een procent, de rechter mag er makkelijker van afwijken en altijd om zekerheid vragen, en de zussen kunnen het samen beëindigen. De rechter kan die regels opzijzetten, in de gekozen lezing ook bij vruchtgebruik. Alleen bij vruchtgebruik eindigt het
door het verstrijken van een termijn volgens art. 4:177 lid 1 en geldt art. 4:170 over het verdelen van een gemeenschap. -/
theorem art3_168_vakantiehuis (v : Nat) (w : Bool) : geleendBewindsloon v none w = eenPercent v ∧ geleendBewindsloon 100000 (some { bedrag := 5000, onvoorzieneOmstandigheden := false }) true = 5000 ∧ bewindvoerdersloon 100000 none (some { bedrag := 5000, onvoorzieneOmstandigheden := false }) = 1000 ∧
    geleendBewindZekerheid false true = true ∧ geleendBewindZekerheid false false = false ∧ geleendBewindZekerheid true false = true ∧ geleendBewindOpgeheven true false false = true ∧ geleendBewindOpgeheven false true true = true ∧ geleendBewindOpgeheven false false true = false ∧
    ((List.range 30).map (· + 153)).filter (Geleendbewind.gemeenschap.geldt · 1) = [154, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 168, 172, 173, 174] ∧
    ((List.range 30).map (· + 153)).filter (fun a => Geleendbewind.vruchtgebruik.geldt a 1 && !Geleendbewind.gemeenschap.geldt a 1) = [170, 177] ∧ Geleendbewind.vruchtgebruik.geldt 177 2 = false ∧ Geleendbewind.gemeenschap.geldt 159 1 true = false ∧ Geleendbewind.vruchtgebruik.geldt 159 1 true = false := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide⟩

end Wetgeving.BurgerlijkWetboek
