# Invoeringsbesluit Omgevingswet

BWBR0044923, toestand van 2026-12-02, [brontekst](https://wetten.overheid.nl/BWBR0044923/2026-12-02).

## Uitgewerkt

- [Stb. 2020, 400](https://zoek.officielebekendmakingen.nl/stb-2020-400.html)
- [Activiteit](H07/Activiteit.lean) (`art22_41_vanToepassing`, `art22_44_regelt`, `art22_18_regelt`, `art22_20_regelt`), [Geluid](H07/Geluid.lean) (`art22_63_waarde`, `art22_70_buitenBeschouwing`, `art22_73_waardenGeldenNiet`, `art22_239_overtreding`, `art8_2_2_blijftGelden`) en [Opslag](H07/Opslag.lean) (`art22_53_regelt`, `art22_240_art22_246_regelt`, `bruidsschat_voorziet`).
- [Vergunning van rechtswege](H08/VergunningVanRechtswege.lean): hoe lang iemand mag doorgaan met iets waarvoor sinds 1 januari 2024 een vergunning nodig is, bij rijkswateren en rijkswegen (art. 8.1.11–8.1.13).
- De wettenbank geeft bij art. 7.1 de planregels niet. Zij zijn samengesteld uit Stb. 2020, 400 met Stb. 2020, 557, Stb. 2021, 98, Stb. 2022, 172 en Stb. 2022, 181, en vergeleken met de plantekst van Nissewaard in [Gemeenteblad 2026, 333682](https://zoek.officielebekendmakingen.nl/gmb-2026-333682.pdf). De gemeente noemt de wijzigingen daarin uitsluitend technisch.
- Op 26 december 2026 zijn art. 22.18, 22.20, 22.41, 22.42, 22.44, 22.53, 22.54, 22.63, 22.67, 22.70, 22.73, 22.239, 22.240 en 22.246 opnieuw met de hand vergeleken met die plantekst van 14 juli 2026. De wettenbank noemt voor art. 7.1 geen wijziging sinds 1 januari 2024. Er zijn geen fouten gevonden.
- De versie van 2 december 2026 wijzigt alleen art. 8.1.7 lid 2 (vier artikelen van het Besluit activiteiten leefomgeving erbij); dat artikel is hier niet uitgewerkt. Art. 7.1 is in de wettenbank hetzelfde gebleven.
- De Vangnetregeling Omgevingswet vult de bruidsschat aan. Art. 2.3a, 2.3b en 2.4 daarvan maken uitzonderingen op de geluidregels; zij horen bij de invoer `uitgezonderdGebouw` van `Geluid`. De regeling zelf staat niet in Lean.

## Interpretatiekeuzes

- **Vergunning van rechtswege.** Art. 8.1.12 en 8.1.13 zeggen sinds 1 oktober 2026 dat de vergunning vier of vijf jaar "geldt". Hier geldt een vergunning die op 1 januari 2026 afliep vanaf 1 oktober 2026 weer. Andere lezing: wat is afgelopen, kan niet worden verlengd. Dan hebben deze artikelen geen gevolg.

## Niet uitgewerkt

- Art. 8.2.3 is op 20 september 2025 vervallen; het had geen regel in Lean. Art. 8.3.1 staat in de tekst, maar is nog niet in werking.
