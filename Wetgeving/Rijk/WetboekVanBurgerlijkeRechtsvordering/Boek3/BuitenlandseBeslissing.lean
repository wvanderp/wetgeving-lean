import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, Boek 3: stukken bij een buitenlandse beslissing

Bron: BWBR0001827, toestand 14 juli 2026. Art. 986 lid 2 tot en met 4. <https://wetten.overheid.nl/BWBR0001827/2026-07-14>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Wat de rechtbank bij de stukken kan verlangen (art. 986 lid 3). -/
@[artikel "986" 3]
structure Stukeisen where
  legalisatie : Bool := false
  /-- Een vertaling in het Nederlands die voor eensluidend is verklaard. -/
  vertaling : Bool := false
  deriving DecidableEq, Repr

/-- Wie een vertaling voor eensluidend verklaart (art. 986 lid 3). -/
@[artikel "986" 3]
inductive Eensluidendverklaarder where
  | beedigdVertalerNederland
  /-- Een beëdigde vertaler, toegelaten in het land waar de beslissing is gegeven. -/
  | beedigdVertalerLandVanBeslissing
  /-- De diplomatieke of consulaire vertegenwoordiger van dat land in Nederland. -/
  | vertegenwoordigerInNederland
  | ander
  deriving DecidableEq, Repr

/-- Waarvoor een stuk dient (art. 986 lid 2). -/
@[artikel "986" 2]
inductive Stuksoort where
  /-- De beslissing zelf. -/
  | beslissing
  /-- Een stuk "waardoor kan worden vastgesteld dat zij uitvoerbaar is in het land, waar zij is gewezen". -/
  | uitvoerbaarheid
  deriving DecidableEq, Repr

/-- Een stuk dat de verzoeker overlegt. -/
@[artikel "986" 2, artikel "986" 3]
structure Overgelegdstuk where
  soort : Stuksoort
  /-- Het is een authentiek afschrift. -/
  authentiek : Bool := true
  gelegaliseerd : Bool := false
  /-- Wie de vertaling voor eensluidend verklaarde; `none`: er is geen vertaling. -/
  vertaling : Option Eensluidendverklaarder := none
  deriving DecidableEq, Repr

/-- Art. 986 lid 3: heeft dit stuk wat de rechtbank verlangt? Legalisatie en vertaling gelden per stuk, voor de beslissing en voor de overige stukken. Een vertaling telt alleen als een van de drie
genoemden haar voor eensluidend verklaart. -/
@[artikel "986" 3]
def Overgelegdstuk.voldoet (s : Overgelegdstuk) (verlangd : Stukeisen) : Bool :=
  (!verlangd.legalisatie || s.gelegaliseerd) && (!verlangd.vertaling || s.vertaling.any (· != .ander))

/-- Art. 986 lid 2: zijn beide soorten stukken er: "een authentiek afschrift van de beslissing" en stukken over de uitvoerbaarheid? -/
@[artikel "986" 2]
def art986_lid2_compleet (stukken : List Overgelegdstuk) : Bool :=
  stukken.any (fun s => s.soort == .beslissing && s.authentiek) && stukken.any (·.soort == .uitvoerbaarheid)

/-- Hoe de rechtbank met de stukken verder gaat. -/
@[artikel "986" 4]
inductive Stukkenvervolg where
  | voldoende
  /-- Lid 4: "wordt de verzoeker de gelegenheid tot aanvulling gegeven". -/
  | gelegenheidTotAanvulling
  | onvoldoende
  deriving DecidableEq, Repr

/-- Art. 986 lid 4: zijn de stukken niet genoegzaam, dan krijgt de verzoeker eerst de gelegenheid tot aanvulling. -/
@[artikel "986" 4]
def art986_lid4_vervolg (genoegzaam gelegenheidGehad : Bool) : Stukkenvervolg := if genoegzaam then .voldoende else if gelegenheidGehad then .onvoldoende else .gelegenheidTotAanvulling

/-- Art. 986 lid 2, 3 en 4: de stukken van lid 2 moeten er altijd zijn, en elk overgelegd stuk moet hebben wat de rechtbank verlangt (lid 3): "de beslissing en de overige overgelegde stukken". -/
@[artikel "986" 2, artikel "986" 3, artikel "986" 4]
def art986_stukken (verlangd : Stukeisen) (overgelegd : List Overgelegdstuk) (gelegenheidGehad : Bool) : Stukkenvervolg :=
  art986_lid4_vervolg (art986_lid2_compleet overgelegd && overgelegd.all (·.voldoet verlangd)) gelegenheidGehad

/-- **Een verzoek strandt nooit op de stukken zonder dat de verzoeker ze mocht aanvullen**, maar een verzoek zonder stukken is nooit genoeg, ook als de rechtbank niets extra's verlangt. -/
theorem art986_lid4_eerstAanvullen (v : Stukeisen) (o : List Overgelegdstuk) :
    art986_stukken v o false ≠ .onvoldoende ∧ art986_stukken v [] false = .gelegenheidTotAanvulling ∧ art986_stukken v [] true = .onvoldoende := by
  refine ⟨?_, rfl, rfl⟩
  unfold art986_stukken art986_lid4_vervolg; split <;> simp

/-- **Het vonnis alleen is niet genoeg: er moet ook uit blijken dat het in het andere land uitvoerbaar is**; en een gewone kopie van het vonnis is geen authentiek afschrift. -/
theorem art986_lid2_beide :
    let vonnis : Overgelegdstuk := { soort := .beslissing }
    let bewijs : Overgelegdstuk := { soort := .uitvoerbaarheid }
    art986_stukken {} [vonnis, bewijs] true = .voldoende ∧ art986_stukken {} [vonnis] true = .onvoldoende ∧ art986_stukken {} [bewijs] true = .onvoldoende ∧
      art986_stukken {} [{ vonnis with authentiek := false }, bewijs] true = .onvoldoende := by decide

/-- **Een vertaling door een vriend telt niet, die van een beëdigde vertaler wel**, ook als die in het andere land is toegelaten. Alleen het vonnis vertalen of legaliseren is niet genoeg: het geldt ook voor
alle overige stukken, dus ook voor een tweede bewijs van uitvoerbaarheid. -/
theorem art986_lid3_vertaling :
    let stuk (s : Stuksoort) (v : Option Eensluidendverklaarder) (l : Bool) : Overgelegdstuk := { soort := s, vertaling := v, gelegaliseerd := l }
    let met (v : Eensluidendverklaarder) := art986_stukken { vertaling := true } [stuk .beslissing (some v) false, stuk .uitvoerbaarheid (some v) false]
    met .ander false = .gelegenheidTotAanvulling ∧ met .ander true = .onvoldoende ∧ met .beedigdVertalerNederland true = .voldoende ∧
      met .beedigdVertalerLandVanBeslissing true = .voldoende ∧ met .vertegenwoordigerInNederland true = .voldoende ∧
      art986_stukken { vertaling := true } [stuk .beslissing (some .beedigdVertalerNederland) false, stuk .uitvoerbaarheid none false] true = .onvoldoende ∧
      art986_stukken { vertaling := true } [stuk .beslissing (some .beedigdVertalerNederland) false, stuk .uitvoerbaarheid (some .beedigdVertalerNederland) false, stuk .uitvoerbaarheid none false] true = .onvoldoende ∧
      art986_stukken { legalisatie := true } [stuk .beslissing none true, stuk .uitvoerbaarheid none false] true = .onvoldoende ∧
      art986_stukken { legalisatie := true } [stuk .beslissing none true, stuk .uitvoerbaarheid none true] true = .voldoende := by decide

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
