import Basis.Motivering
import Rechtspraak.RaadVanState.DwangsomAsielRvS2022.Maatstaf
import Wetgeving.Europa.HandvestGrondrechten.T06.Rechtspleging
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.NietTijdig
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.NietTijdig2026

/-!
# Het juridische kader: van oordelen naar dwangsom

De vraag of de rechter een dwangsom verbindt aan de opdracht om alsnog te beslissen, als functie van de oordelen die hij
daarvoor moet geven. De zittingsplaatsen Haarlem (24 december 2026) en Amsterdam (3 december 2026) beantwoorden haar allebei
met deze functie. Zo is te zien welk oordeel het verschil maakt.
-/

namespace Rechtspraak.DwangsomAsielHaarlemRb2026

open Wetgeving Vreemdelingenwet2000

/-- Interpretatiekeuze: wanneer is een voorziening "doeltreffend" in de zin van art. 47 Handvest? -/
inductive Lezing where
  /-- Haarlem, r.o. 6.2 en 6.3: als de vreemdeling naar de rechter kan en die een nieuwe termijn kan stellen. -/
  | toegangEnTermijn
  /-- Amsterdam, r.o. 9.3, en de Afdeling in 2022, r.o. 5.5: alleen als de rechter ook een middel heeft om zijn uitspraak te
  doen naleven. -/
  | middelTotNaleving
  deriving DecidableEq, Repr

/-- De oordelen waarvan de uitkomst afhangt. -/
structure Oordelen where
  /-- Tijdig beslissen is een door het Unierecht gewaarborgd recht. -/
  gewaarborgd : Bool
  lezing : Lezing
  /-- Een ander middel, zoals schadevergoeding achteraf (art. 8:88 Awb), dwingt voldoende tot naleving. -/
  anderMiddel : Bool
  /-- Afschaffing maakt het uitoefenen van het recht onmogelijk of uiterst moeilijk (doeltreffendheidsbeginsel). -/
  strijdDoeltreffendheid : Bool
  /-- Een vergelijkbare nationale vordering wordt beter behandeld (gelijkwaardigheidsbeginsel). -/
  strijdGelijkwaardigheid : Bool
  /-- Strijd met het vertrouwens-, rechtszekerheids- of evenredigheidsbeginsel. -/
  strijdAndereBeginselen : Bool
  deriving DecidableEq, Repr

/-- Is de voorziening die de wet biedt doeltreffend? Beroep en termijn volgen uit art. 6:2 onder b Awb en 71c Vw 2000; of de
rechter een dwangsom heeft, volgt uit art. 71b. -/
@[overweging "6.2", overweging "6.3"]
def doeltreffend (v : Versie71b) (o : Oordelen) : Bool :=
  match o.lezing with
  | .toegangEnTermijn => !art71b_uitgesloten v .art6_2_b && (art71c_opdracht true 14).isSome
  | .middelTotNaleving =>
      DwangsomAsielRvS2022.voldoendeRechtsbescherming (rechterlijkeDwangsomMogelijk v) o.anderMiddel

/-- De uitsluiting van de dwangsom is in strijd met het Unierecht en blijft daarom buiten toepassing: door art. 47 Handvest
of door een van de beginselen die een lidstaat in acht moet nemen als hij verdergaande bescherming terugdraait (r.o. 7.1). -/
@[overweging "5", overweging "6", overweging "7.1"]
def strijdMetUnierecht (v : Versie71b) (o : Oordelen) : Bool :=
  !HandvestGrondrechten.art47_inAchtGenomen o.gewaarborgd true (doeltreffend v o) ||
    (o.gewaarborgd && (o.strijdDoeltreffendheid || o.strijdGelijkwaardigheid || o.strijdAndereBeginselen))

/-- Verbindt de rechter een dwangsom aan zijn opdracht (art. 8:55d lid 2 Awb)? Alleen als het beroep gegrond is, er nog geen
besluit ligt, en art. 71b Vw 2000 dat niet uitsluit of buiten toepassing blijft. -/
@[overweging "4.4", overweging "9.2", overweging "10.2"]
def dwangsom (v : Versie71b) (gegrond bekendgemaakt : Bool) (o : Oordelen) : Bool :=
  Awb.art8_55d_opdrachtNodig gegrond bekendgemaakt &&
    (!art71b_uitgesloten v .art8_55d || strijdMetUnierecht v o)

/-- De dwangsom in een zaak als deze: gegrond beroep, nog geen besluit, recht sinds 16 oktober 2026. -/
def dwangsomNu (o : Oordelen) : Bool := dwangsom .oktober2026 true false o

/-- Wat een uitspraak over elk punt vaststelt; `none`: niets. -/
structure Vaststellingen where
  gewaarborgd : Vaststelling := none
  lezing : Option Lezing := none
  anderMiddel : Vaststelling := none
  strijdDoeltreffendheid : Vaststelling := none
  strijdGelijkwaardigheid : Vaststelling := none
  strijdAndereBeginselen : Vaststelling := none

/-- Alle volledige oordelen die passen bij wat is vastgesteld. -/
def Vaststellingen.aanvullingen (v : Vaststellingen) : List Oordelen :=
  v.gewaarborgd.opties.flatMap fun gewaarborgd =>
  (match v.lezing with
    | some l => [l]
    | none => [.toegangEnTermijn, .middelTotNaleving]).flatMap fun lezing =>
  v.anderMiddel.opties.flatMap fun anderMiddel =>
  v.strijdDoeltreffendheid.opties.flatMap fun strijdDoeltreffendheid =>
  v.strijdGelijkwaardigheid.opties.flatMap fun strijdGelijkwaardigheid =>
  v.strijdAndereBeginselen.opties.map fun strijdAndereBeginselen =>
    { gewaarborgd, lezing, anderMiddel, strijdDoeltreffendheid, strijdGelijkwaardigheid, strijdAndereBeginselen }

/-- De oordelen passen bij de vaststellingen. -/
def Vaststellingen.strookt (v : Vaststellingen) (o : Oordelen) : Prop :=
  v.gewaarborgd.strookt o.gewaarborgd ∧ (v.lezing = none ∨ v.lezing = some o.lezing) ∧
  v.anderMiddel.strookt o.anderMiddel ∧ v.strijdDoeltreffendheid.strookt o.strijdDoeltreffendheid ∧
  v.strijdGelijkwaardigheid.strookt o.strijdGelijkwaardigheid ∧
  v.strijdAndereBeginselen.strookt o.strijdAndereBeginselen

/-- `aanvullingen` slaat geen mogelijkheid over: alles wat strookt, staat erin. -/
theorem Vaststellingen.volledig (v : Vaststellingen) (o : Oordelen) (h : v.strookt o) : o ∈ v.aanvullingen := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hl : o.lezing ∈ (match v.lezing with
      | some l => [l]
      | none => [.toegangEnTermijn, .middelTotNaleving] : List Lezing) := by
    rcases h2 with h | h <;> rw [h]
    · cases o.lezing <;> simp
    · simp
  simp only [aanvullingen, List.mem_flatMap, List.mem_map]
  exact ⟨_, (Vaststelling.mem_opties _ _).2 h1, _, hl, _, (Vaststelling.mem_opties _ _).2 h3,
    _, (Vaststelling.mem_opties _ _).2 h4, _, (Vaststelling.mem_opties _ _).2 h5,
    _, (Vaststelling.mem_opties _ _).2 h6, rfl⟩

/-! ## Waar de uitkomst van afhangt -/

/-- De dwangsom volgt precies als het recht op tijdig beslissen door het Unierecht wordt gewaarborgd, en daarbij de rechter
een middel tot naleving nodig heeft dat er niet is, of een ander beginsel wordt geschonden. -/
theorem dwangsomNu_iff (o : Oordelen) :
    dwangsomNu o = true ↔
      o.gewaarborgd = true ∧
        ((o.lezing = .middelTotNaleving ∧ o.anderMiddel = false) ∨
          o.strijdDoeltreffendheid = true ∨ o.strijdGelijkwaardigheid = true ∨ o.strijdAndereBeginselen = true) := by
  obtain ⟨g, l, a, d, e, b⟩ := o
  cases g <;> cases l <;> cases a <;> cases d <;> cases e <;> cases b <;> decide

/-- Zijn de beginselen niet geschonden en is er geen ander middel, dan beslist alleen de lezing van "doeltreffend". -/
theorem lezing_beslist (o : Oordelen) (hg : o.gewaarborgd = true) (ha : o.anderMiddel = false)
    (hd : o.strijdDoeltreffendheid = false) (he : o.strijdGelijkwaardigheid = false)
    (hb : o.strijdAndereBeginselen = false) : dwangsomNu o = true ↔ o.lezing = .middelTotNaleving := by
  simp [dwangsomNu_iff, *]

/-- Onder het recht van vóór 16 oktober 2026 verbindt de rechter altijd een dwangsom, hoe hij ook over het Unierecht
denkt. -/
theorem oudRecht_altijdDwangsom (o : Oordelen) : dwangsom .april2025 true false o = true := rfl

end Rechtspraak.DwangsomAsielHaarlemRb2026
