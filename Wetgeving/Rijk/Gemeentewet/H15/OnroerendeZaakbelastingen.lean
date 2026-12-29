import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEnPacht
import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen

/-!
# Gemeentewet, hoofdstuk XV: de onroerende-zaakbelastingen en de belastingen op ruimten en leegstand (art. 220–221a)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

De waarde komt uit de Wet waardering onroerende zaken en is hier invoer. Waarden zijn in hele euro's, percentages in duizendsten van een
procent en belastingbedragen in centen; de wet zegt niets over afronding.
-/

namespace Wetgeving.Gemeentewet

/-- "In hoofdzaak" (art. 220, 220a lid 2 en 220e). Interpretatiekeuze: ten minste 70%, het gebruikelijke begrip in het belastingrecht. De
wet noemt geen getal; naar het gewone taalgebruik zou meer dan de helft genoeg zijn. -/
@[artikel "220a" 2]
def inHoofdzaak (deel geheel : Nat) : Bool := decide (0 < geheel) && decide (70 * geheel ≤ 100 * deel)

/-- Art. 220a lid 2 en 220e: hoe een deel van de zaak met wonen samenhangt. -/
@[artikel "220a" 2, artikel "220e"]
inductive Woonfunctie where
  /-- Het deel dient tot woning of is "volledig dienstbaar" aan woondoeleinden: het telt mee bij art. 220a lid 2. -/
  | volledig
  /-- Het deel dient in hoofdzaak tot woning of is "in hoofdzaak dienstbaar": het telt alleen mee bij art. 220e. -/
  | inHoofdzaak
  | geen
  deriving DecidableEq, Repr

/-- Art. 220d lid 1: wat buiten de heffingsmaatstaf blijft. Of een deel hieronder valt, is een feit (invoer). -/
@[artikel "220d" 1, artikel "220d" 2]
inductive Vrijstelling where
  | cultuurgrond            -- a
  | glasopstanden           -- b
  | eredienst               -- c
  | landgoed                -- d: Natuurschoonwet 1928
  | natuurterrein           -- e
  | wegenEnSpoor            -- f
  | waterwerken             -- g
  | afvalwaterzuivering     -- h
  | inVerordening           -- i: door de gemeente zelf bepaald
  | werktuigen              -- j
  deriving DecidableEq, Repr

/-- Een deel van een onroerende zaak met zijn waarde. -/
@[artikel "220c", artikel "220d" 1]
structure Deel where
  waarde : Nat
  wonen : Woonfunctie := .geen
  /-- Het deel dient als woning (niet slechts dienstbaar): de uitzondering in art. 220d lid 1 onder c, g en h. -/
  isWoning : Bool := false
  gebouwd : Bool := true
  vrijstelling : Option Vrijstelling := none
  deriving DecidableEq, Repr

/-- Art. 220d lid 1: geldt de vrijstelling voor dit deel? Woningen in een kerk, waterwerk of zuivering en gebouwen op een landgoed blijven
belast. -/
@[artikel "220d" 1]
def Deel.vrijgesteld (d : Deel) : Bool :=
  match d.vrijstelling with
  | none => false
  | some .eredienst | some .waterwerken | some .afvalwaterzuivering => !d.isWoning
  | some .landgoed => !d.gebouwd
  | some _ => true

/-- Art. 220d lid 1 onder a en lid 2: grond die "ten behoeve van de land- of bosbouw" bedrijfsmatig wordt gebruikt, is vrijgestelde cultuurgrond. Wat landbouw is, zegt
art. 7:312 BW. -/
@[artikel "220d" 1, artikel "220d" 2]
def Vrijstelling.voorGrond (tak : BurgerlijkWetboek.Art7_312_Tak) (bedrijfsmatig : Bool) : Option Vrijstelling :=
  if BurgerlijkWetboek.art7_312_landbouw tak bedrijfsmatig || (tak == .bosbouw && bedrijfsmatig) then some .cultuurgrond else none

/-- **Een productiebos is geen landbouw, maar wel vrijgesteld**: de Gemeentewet noemt de bosbouw die het Burgerlijk Wetboek uitzondert er weer bij. Een hobbyweide is
belast. -/
theorem art220d_bosbouw (t : BurgerlijkWetboek.Art7_312_Tak) : BurgerlijkWetboek.art7_312_landbouw .bosbouw true = false ∧ Vrijstelling.voorGrond t true = some .cultuurgrond ∧
    Vrijstelling.voorGrond t false = none := by cases t <;> decide

vereist Natuurschoonwet1928 art "1" voor Vrijstelling omdat "lid 1 onder d: aangewezen landgoed"

/-- Een onroerende zaak in de zin van art. 220a lid 1: de delen met hun waarde op grond van de Wet WOZ, of zonder zo'n waarde op grond van
art. 220d lid 4. -/
@[artikel "220a" 1, artikel "220c", artikel "220d" 3, artikel "220d" 4]
structure OnroerendeZaak where
  delen : List Deel
  deriving DecidableEq, Repr

vereist WetWaarderingOnroerendeZaken art "16" voor OnroerendeZaak omdat "hoofdstuk III: wat één onroerende zaak is"
vereist WetWaarderingOnroerendeZaken art "22" voor OnroerendeZaak omdat "hoofdstuk IV: de vastgestelde waarde"
vereist WetWaarderingOnroerendeZaken art "17" voor OnroerendeZaak omdat "art. 220d lid 3 en 4: waardebepaling"
vereist WetWaarderingOnroerendeZaken art "18" voor OnroerendeZaak omdat "art. 220d lid 3 en 4: waardepeildatum"
vereist WetWaarderingOnroerendeZaken art "20" voor OnroerendeZaak omdat "art. 220d lid 3 en 4: lid 2 van dat artikel"

/-- De waarde van de delen die aan een voorwaarde voldoen. -/
@[artikel "220c"]
def waardeVan (p : Deel → Bool) (delen : List Deel) : Nat := ((delen.filter p).map (·.waarde)).sum

/-- Een strengere voorwaarde geeft nooit een hogere waarde. -/
theorem waardeVan_le (p q : Deel → Bool) (h : ∀ d, p d = true → q d = true) (delen : List Deel) :
    waardeVan p delen ≤ waardeVan q delen := by
  induction delen with
  | nil => simp [waardeVan]
  | cons d ds ih =>
    simp only [waardeVan] at ih ⊢
    cases hp : p d with
    | true => simp [hp, h d hp]; omega
    | false => cases hq : q d <;> simp [hp, hq] <;> omega

namespace OnroerendeZaak

/-- Art. 220c: de hele vastgestelde waarde. -/
@[artikel "220c"]
def waarde (z : OnroerendeZaak) : Nat := waardeVan (fun _ => true) z.delen

/-- Art. 220a lid 2: de zaak dient in hoofdzaak tot woning. -/
@[artikel "220a" 2]
def woning (z : OnroerendeZaak) : Bool := inHoofdzaak (waardeVan (·.wonen == .volledig) z.delen) z.waarde

/-- Art. 220c en 220d: de maatstaf voor de eigenarenbelasting. -/
@[artikel "220c", artikel "220d" 1]
def maatstafEigenaar (z : OnroerendeZaak) : Nat := waardeVan (!·.vrijgesteld) z.delen

/-- Art. 220e: voor de gebruikersbelasting blijven ook de woongedeelten buiten aanmerking. -/
@[artikel "220e"]
def maatstafGebruiker (z : OnroerendeZaak) : Nat := waardeVan (fun d => !d.vrijgesteld && d.wonen == .geen) z.delen

/-- De maatstaven lopen steeds omlaag: gebruiker, eigenaar, hele waarde. -/
theorem maatstaven (z : OnroerendeZaak) : z.maatstafGebruiker ≤ z.maatstafEigenaar ∧ z.maatstafEigenaar ≤ z.waarde :=
  ⟨waardeVan_le _ _ (by simp_all) _, waardeVan_le _ _ (by simp) _⟩

end OnroerendeZaak

/-- Een winkel (€ 300.000) met een woning erboven (€ 700.000): een woning, want precies 70%. -/
example : (OnroerendeZaak.mk [⟨300000, .geen, false, true, none⟩, ⟨700000, .volledig, true, true, none⟩]).woning = true := by decide

/-- Art. 220a lid 2 vraagt delen die "volledig" dienstbaar zijn, art. 220e delen die dat "in hoofdzaak" zijn. Zo kan een zaak geen woning
zijn, en de gebruiker toch over maar een vijfde van de waarde betalen. -/
theorem woondeel_verschil :
    let z := OnroerendeZaak.mk [⟨600, .volledig, true, true, none⟩, ⟨200, .inHoofdzaak, false, true, none⟩, ⟨200, .geen, false, true, none⟩]
    z.woning = false ∧ z.maatstafGebruiker = 200 ∧ z.maatstafEigenaar = 1000 := by decide

/-! ## De tarieven (art. 220f en 220h) -/

/-- Art. 220 en 220f lid 1: de drie tariefgroepen, elk met één percentage voor iedereen. -/
@[artikel "220", artikel "220f" 1]
structure OzbTarieven where
  /-- Onder a: gebruikers van zaken die geen woning zijn. -/
  gebruiker : Nat
  /-- Onder b: eigenaren van woningen. -/
  eigenaarWoning : Nat
  /-- Onder c: eigenaren van andere zaken. -/
  eigenaarNietWoning : Nat
  deriving DecidableEq, Repr

/-- Art. 220: de twee belastingen. -/
@[artikel "220"]
inductive OzbSoort where
  | gebruiker | eigenaar
  deriving DecidableEq, Repr

/-- Art. 220f lid 2: voor welke zaken het lagere woningtarief kan gelden. -/
@[artikel "220f" 2]
inductive Voorkeurszaak where
  | sportaccommodatie | dorpshuis
  /-- In eigendom of bezit van een sociaal belang behartigende instelling (SBBI). -/
  | sbbi
  /-- In eigendom of bezit van een algemeen nut beogende instelling (ANBI). -/
  | anbi
  deriving DecidableEq, Repr

vereist AlgemeneWetInzakeRijksbelastingen art "2" lid 3 voor Voorkeurszaak omdat "onderdeel m (ANBI) en o (SBBI)"

/-- Art. 220f: het percentage. `voorkeur`: de verordening past lid 2 op deze zaak toe. -/
@[artikel "220f" 1, artikel "220f" 2]
def OzbTarieven.percentage (t : OzbTarieven) (s : OzbSoort) (woning voorkeur : Bool) : Nat :=
  if voorkeur || (s == .eigenaar && woning) then t.eigenaarWoning
  else match s with
    | .gebruiker => t.gebruiker
    | .eigenaar => t.eigenaarNietWoning

/-- Art. 220h: keuzes in de verordening. -/
@[artikel "220h" 1, artikel "220h" 2]
structure OzbDrempels where
  /-- Lid 1: geen belasting als de maatstaf hieronder blijft (0: geen drempel). -/
  maatstaf : Nat := 0
  /-- Lid 2: belastingbedragen tot en met dit aantal centen worden niet ingevorderd (0: geen grens). -/
  invordering : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 220h: ten hoogste € 12.000 en € 10. -/
@[artikel "220h" 1, artikel "220h" 2]
def OzbDrempels.geldig (d : OzbDrempels) : Bool := decide (d.maatstaf ≤ 12000) && decide (d.invordering ≤ 1000)

namespace OnroerendeZaak

/-- De maatstaf van elke belasting. -/
@[artikel "220c", artikel "220e"]
def maatstaf (z : OnroerendeZaak) : OzbSoort → Nat
  | .gebruiker => z.maatstafGebruiker
  | .eigenaar => z.maatstafEigenaar

/-- Art. 220, 220f en 220h lid 1: de belasting in centen. Voor een woning is er geen gebruikersbelasting. -/
@[artikel "220", artikel "220f" 1, artikel "220h" 1]
def belasting (z : OnroerendeZaak) (t : OzbTarieven) (d : OzbDrempels) (s : OzbSoort) (voorkeur : Bool := false) : Nat :=
  if (s == .gebruiker && z.woning) || decide (z.maatstaf s < d.maatstaf) then 0
  else z.maatstaf s * t.percentage s z.woning voorkeur / 1000

/-- Wie in een woning woont, betaalt nooit de gebruikersbelasting, ook niet over een kantoor aan huis. -/
theorem woning_geenGebruikersbelasting (z : OnroerendeZaak) (t : OzbTarieven) (d : OzbDrempels) (v : Bool) (h : z.woning = true) :
    z.belasting t d .gebruiker v = 0 := by simp [belasting, h]

end OnroerendeZaak

/-- De drempel werkt als een klif: net eronder niets, erop over de hele waarde. -/
example : let t : OzbTarieven := ⟨200, 100, 300⟩
    let zaak (w : Nat) := OnroerendeZaak.mk [⟨w, .geen, false, true, none⟩]
    (zaak 11999).belasting t ⟨12000, 0⟩ .eigenaar = 0 ∧ (zaak 12000).belasting t ⟨12000, 0⟩ .eigenaar = 3600 := by decide

/-- Art. 220h lid 2: wat van de bedragen op één aanslagbiljet wordt ingevorderd. `samen`: de verordening telt ze als één bedrag.
Interpretatiekeuze: "tot maximaal € 10" is tot en met het gekozen bedrag. -/
@[artikel "220h" 2]
def OzbDrempels.inTeVorderen (d : OzbDrempels) (samen : Bool) (bedragen : List Nat) : Nat :=
  if samen then (if bedragen.sum ≤ d.invordering then 0 else bedragen.sum) else (bedragen.filter (d.invordering < ·)).sum

/-- Samentellen is nadelig voor de burger met veel kleine bedragen: twee keer € 6 is los niets, samen € 12. -/
example : (OzbDrempels.mk 0 1000).inTeVorderen false [600, 600] = 0 ∧ (OzbDrempels.mk 0 1000).inTeVorderen true [600, 600] = 1200 := by
  decide

/-! ## Wie betaalt (art. 220 en 220b) -/

/-- Art. 220 onder a en b en 221 lid 1: het begin van het kalenderjaar beslist. -/
@[artikel "220", artikel "221" 1]
def art220_peildatum (jaar : Nat) : Datum := ⟨jaar, 1, 1⟩

/-- Art. 220: wie voor het hele jaar belastingplichtig is. `op d`: eigenaar of gebruiker op die dag. -/
@[artikel "220"]
def art220_belastingplichtige {P : Type} (op : Datum → Option P) (jaar : Nat) : Option P := op (art220_peildatum jaar)

/-- Een overdracht in de loop van het jaar verandert niets: alleen de stand van 1 januari telt. -/
theorem art220_overdrachtTeltNiet {P : Type} (op op' : Datum → Option P) (jaar : Nat)
    (h : op (art220_peildatum jaar) = op' (art220_peildatum jaar)) :
    art220_belastingplichtige op jaar = art220_belastingplichtige op' jaar := h

/-- Art. 220b lid 1: hoe een zaak wordt gebruikt. -/
@[artikel "220b" 1]
inductive Gebruik (P : Type) where
  | zelf (gebruiker : P)
  /-- Onder a: een deel is in gebruik gegeven, bijvoorbeeld een kamer. -/
  | deel (gever nemer : P)
  /-- Onder b: ter beschikking gesteld voor volgtijdig gebruik, bijvoorbeeld een vakantiehuis. -/
  | volgtijdig (gever nemer : P)
  deriving DecidableEq, Repr

/-- Art. 220b lid 1: wie als gebruiker geldt. -/
@[artikel "220b" 1]
def Gebruik.belastingplichtige {P : Type} : Gebruik P → P
  | .zelf p | .deel p _ | .volgtijdig p _ => p

/-- Art. 220b lid 1: op wie de belastingplichtige de belasting "als zodanig" mag verhalen. -/
@[artikel "220b" 1]
def Gebruik.verhaalOp {P : Type} : Gebruik P → Option P
  | .zelf _ => none
  | .deel _ n | .volgtijdig _ n => some n

/-- Art. 220b lid 2: genothebbende is wie bij het begin van het jaar in de basisregistratie kadaster staat, tenzij blijkt dat die het niet
is. `blijkt`: `none` zolang niets anders blijkt, anders de werkelijke genothebbende (als die bekend is). -/
@[artikel "220b" 2]
def art220b_lid2_genothebbende {P : Type} (kadaster : Option P) (blijkt : Option (Option P)) : Option P := blijkt.getD kadaster

/-! ## Art. 221: roerende woon- en bedrijfsruimten -/

/-- Een ruimte zoals een woonboot. -/
@[artikel "221" 1]
structure Ruimte where
  duurzaamAanPlaatsGebonden : Bool
  /-- Dient tot permanente bewoning of permanent gebruik. -/
  permanent : Bool
  onroerend : Bool
  deriving DecidableEq, Repr

/-- Art. 221 lid 1: de ruimtebelastingen kunnen worden geheven. -/
@[artikel "221" 1]
def Ruimte.belastbaar (r : Ruimte) : Bool := r.duurzaamAanPlaatsGebonden && r.permanent && !r.onroerend

/-- Art. 221 lid 2 en 3: dezelfde berekening en hetzelfde tarief als voor onroerende zaken. Art. 220a lid 1 en 220c gelden niet, want een
WOZ-waarde is er niet; de waarde volgt uit art. 17 en 18 van de Wet WOZ. -/
@[artikel "221" 2, artikel "221" 3]
def Ruimte.belasting (r : Ruimte) (z : OnroerendeZaak) (ozb : OzbTarieven) (d : OzbDrempels) (s : OzbSoort) : Nat :=
  if r.belastbaar then z.belasting ozb d s else 0

vereist WetWaarderingOnroerendeZaken art "17" voor Ruimte.belasting omdat "lid 2: waardebepaling van roerende ruimten"
vereist WetWaarderingOnroerendeZaken art "18" voor Ruimte.belasting omdat "lid 2: waardepeildatum van roerende ruimten"

/-- Een ruimte wordt nooit dubbel belast: is zij onroerend, dan geldt alleen art. 220. -/
theorem Ruimte.nietDubbel (r : Ruimte) (z : OnroerendeZaak) (t : OzbTarieven) (d : OzbDrempels) (s : OzbSoort)
    (h : r.onroerend = true) : r.belasting z t d s = 0 := by simp [belasting, belastbaar, h]

/-! ## Art. 221a: leegstandbelasting -/

/-- Een leegstaande woning (art. 221a lid 1). -/
@[artikel "221a" 1]
structure Leegstand where
  /-- Een zelfstandige woongelegenheid (art. 1 onder a Leegstandwet). -/
  woning : Bool
  /-- De eerste dag van de leegstand (art. 1 onder d Leegstandwet). Gebruik voor de schijn telt daar als leegstand. -/
  sinds : Datum
  deriving DecidableEq, Repr

vereist Leegstandwet art "1" voor Leegstand omdat "onderdeel a en d: woning en leegstaan"

/-- Art. 221a lid 1: kan voor dit jaar leegstandbelasting worden geheven? Alleen als de woning langer dan twaalf maanden leegstaat.
Interpretatiekeuze: dat wordt net als het genot bekeken bij het begin van het kalenderjaar. De andere lezing belast ook een woning die pas
in de loop van het jaar langer dan twaalf maanden leegstaat. -/
@[artikel "221a" 1]
def Leegstand.belastbaar (l : Leegstand) (jaar : Nat) : Bool :=
  l.woning && decide (Kalender.maandenLater l.sinds.nr 12 < (art220_peildatum jaar).nr)

/-- Art. 221a lid 1: de belasting is voor wie bij het begin van het jaar het genot heeft krachtens eigendom, bezit of beperkt recht; de
gebruiker betaalt haar nooit. -/
@[artikel "221a" 1]
def Leegstand.belastingplichtige {P : Type} (l : Leegstand) (genot : Datum → Option P) (jaar : Nat) : Option P :=
  if l.belastbaar jaar then art220_belastingplichtige genot jaar else none

/-- **Een woning kan bijna twee jaar onbelast leegstaan.** Leeg vanaf 1 januari 2025 is op 1 januari 2026 precies twaalf maanden, en dat is
niet langer. De eerste belasting komt dan in 2027; een dag eerder leeg geeft al belasting over 2026. -/
theorem art221a_bijnaTweeJaar : (Leegstand.mk true ⟨2025, 1, 1⟩).belastbaar 2026 = false ∧
    (Leegstand.mk true ⟨2025, 1, 1⟩).belastbaar 2027 = true ∧ (Leegstand.mk true ⟨2024, 12, 31⟩).belastbaar 2026 = true := by
  decide +kernel

/-- Verkoop in de loop van het jaar verschuift de belasting niet. -/
theorem Leegstand.verkoopTeltNiet {P : Type} (l : Leegstand) (g g' : Datum → Option P) (jaar : Nat)
    (h : g (art220_peildatum jaar) = g' (art220_peildatum jaar)) :
    l.belastingplichtige g jaar = l.belastingplichtige g' jaar := by
  simp [belastingplichtige, art220_belastingplichtige, h]

end Wetgeving.Gemeentewet
